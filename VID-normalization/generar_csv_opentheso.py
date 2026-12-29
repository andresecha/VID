# -*- coding: utf-8 -*-
"""
generar_csv_opentheso.py
========================

Genera un CSV listo para importar en Opentheso a partir del
*Vocabulaire International de Diplomatique* (VID), que en este repositorio
existe en dos formas complementarias:

  1. VID.rdf.xml  -> "SKOS" (entre comillas): estructura con identificadores,
     etiquetas, definiciones y relaciones jerárquicas/asociativas resueltas a id.
  2. ...München.html -> la página web original, cuyo texto contiene MUCHAS
     referencias cruzadas marcadas con asterisco (*) que NO están todas en el RDF.

El objetivo es NO PERDER riqueza semántica. Por eso el script:
  - toma la estructura limpia (ids, etiquetas, definiciones, jerarquía) del RDF;
  - reconstruye las etiquetas preferentes/alternativas POR LENGUA (en el RDF casi
    todo lo no francés está como altLabel: aquí el primer término de cada lengua
    se promueve a prefLabel y el resto quedan como alternativos);
  - FUSIONA las relaciones asociativas del RDF con las referencias cruzadas del
    HTML, resolviéndolas a identificadores, de modo que ninguna se pierda;
  - escribe informes de verificación para poder auditar qué se ha conservado y
    qué no se ha podido resolver automáticamente.

Formato de salida: CSV de Opentheso (separador coma, valores múltiples con "##",
cabeceras tipo skos:prefLabel@fr, codificación UTF-8). Véase la documentación
oficial: https://opentheso.hypotheses.org/45 y /5174.

Uso:
    python3 generar_csv_opentheso.py
    python3 generar_csv_opentheso.py --rdf VID.rdf.xml --html pagina.html --salida vid_opentheso.csv
"""

import argparse
import csv
import html as modulo_html
import os
import re
import sys
import unicodedata
import xml.etree.ElementTree as ET
from collections import defaultdict, OrderedDict


# ---------------------------------------------------------------------------
# CONSTANTES Y ESPACIOS DE NOMBRES
# ---------------------------------------------------------------------------

# Espacios de nombres usados en el RDF/XML del VID.
ESPACIO_RDF = "{http://www.w3.org/1999/02/22-rdf-syntax-ns#}"
ESPACIO_SKOS = "{http://www.w3.org/2004/02/skos/core#}"
ESPACIO_XML_LANG = "{http://www.w3.org/XML/1998/namespace}lang"

# Separadores exigidos por el importador CSV de Opentheso.
SEPARADOR_CAMPOS_CSV = ","
SEPARADOR_VALORES_MULTIPLES = "##"

# Lengua principal del tesauro (en el VID, el francés es la lengua de referencia:
# es la única que aparece como prefLabel y la única que lleva definición).
LENGUA_PRINCIPAL = "fr"

# Identificador del concepto "Diplomatique" (raíz del esquema). No es un concepto
# propiamente dicho sino el asunto global del tesauro: se extrae a un fichero
# Markdown para la descripción del tesauro y NO se exporta como concepto.
IDENTIFICADOR_DIPLOMATIQUE = "VID_0"

# Marca que se añade a las etiquetas generadas automáticamente para los conceptos
# "sección" que no tenían cabecera propia, para poder localizarlas y revisarlas.
MARCA_PROVISIONAL = "(provisional)"

# Separador del marcador de sub-entrada. Patrones (decisión del usuario):
#   - sub-entrada CON etiqueta idéntica al padre -> "<etiqueta>-a" (p. ej. "chirographe-a")
#   - sub-entrada SIN etiqueta propia            -> "[<etiqueta del padre>]-a"
#   - sub-entrada con término propio DISTINTO    -> se deja intacta (sin letra)
SEPARADOR_SUBENTRADA = "-"

# Longitud máxima de la cabecera sintetizada a partir de una definición.
LONGITUD_MAXIMA_CABECERA_SINTETIZADA = 60

# Cita bibliográfica base para las notas históricas (editable). La página exacta
# se añade al final: "..., p. 45.". Se construye a partir de la nota del esquema
# del RDF: "Vocabulaire international de la diplomatique, ed. Maria Milagros Carcel
# Orti, 2. ed., Valencia 1997 (Colleccio Oberta)".
CITA_BIBLIOGRAFICA_BASE = (
    "Vocabulaire international de la diplomatique, "
    "éd. Maria Milagros Cárcel Ortí, 2e éd., Valencia, 1997"
)

# URL base de cada concepto en el VID en línea (origen). Con el identificador local
# se forma la URL canónica, p. ej. "http://www.cei.lmu.de/VID/#VID_133", que se
# exporta como skos:exactMatch (enlace externo al recurso original del VID).
URL_BASE_CONCEPTO_VID = "http://www.cei.lmu.de/VID/#"

# Padre (broader) manual para las sub-entradas huérfanas cuyo identificador BASE no
# existe como concepto en el VID (p. ej. VID_166a-d, cuyo "VID_166" no existe): sin
# esto quedarían sueltas como "top terms". Editable: {id_huérfano: id_padre}. Solo
# se aplica si el huérfano aún no tiene broader. Padres deducidos de sus conceptos
# hermanos y de la sección del libro (HTML):
#   - VID_166a-d "allure du texte (...)" -> VID_TOC_6  (como VID_167a/b "allure ...")
#   - VID_402a/b (lettre scellée de cire verte, charte) -> VID_TOC_13 (como VID_385 "charte")
BROADER_MANUAL = {
    "VID_166a": "VID_TOC_6",
    "VID_166b": "VID_TOC_6",
    "VID_166c": "VID_TOC_6",
    "VID_166d": "VID_TOC_6",
    "VID_402a": "VID_TOC_13",
    "VID_402b": "VID_TOC_13",
}

# Tratamiento de lenguas/variantes.
# Opentheso espera códigos ISO 639-1 de dos letras. El RDF del VID contiene:
#   - lenguas "antiguas" que NO están en ISO 639-1 (p. ej. 'fro', francés antiguo);
#   - subtags regionales (es-ar, fr-ch, en-sc, de-at, ro-mo) que Opentheso
#     rechazaría como columna.
# Para NO perder esos términos ni su matiz, cada uno se guarda como etiqueta
# ALTERNATIVA de su lengua base, con el CÓDIGO de la variante indicado ENTRE
# PARÉNTESIS dentro del propio texto. Ejemplos de resultado:
#     "grosse (fr-ch)"       -> altLabel@fr   (variante: français de Suisse)
#     "seel (fro)"           -> altLabel@fr   (variante: ancien français)
#     "privilegio (es-ar)"   -> altLabel@es   (variante: espagnol d'Argentine)
# Diccionario: código original -> (lengua_base, texto_de_la_anotación).
# Si la anotación es None, se fusiona en la lengua base SIN paréntesis (se usa
# para 'it-21', que es una errata evidente de 'it').
LENGUAS_VARIANTE = {
    "fro":   ("fr", "fro"),      # ancien français
    "fr-ch": ("fr", "fr-ch"),    # français de Suisse
    "es-ar": ("es", "es-ar"),    # espagnol d'Argentine
    "en-sc": ("en", "en-sc"),    # anglais d'Écosse
    "de-at": ("de", "de-at"),    # allemand d'Autriche
    "ro-mo": ("ro", "ro-mo"),    # roumain de Moldavie
    "it-21": ("it", None),       # errata de 'it'
}


def resolver_lengua(codigo_lengua):
    """Decide a qué columna va una etiqueta y con qué anotación.

    Devuelve una tupla (lengua_base, es_variante, texto_anotacion):
      - lengua_base: el código de columna (ISO 639-1 siempre que sea posible);
      - es_variante: True si la etiqueta es una variante que debe tratarse como
        alternativa (nunca como preferente) y anotarse entre paréntesis;
      - texto_anotacion: lo que irá entre paréntesis, o None.
    """
    if not codigo_lengua:
        return LENGUA_PRINCIPAL, False, None
    if codigo_lengua in LENGUAS_VARIANTE:
        lengua_base, anotacion = LENGUAS_VARIANTE[codigo_lengua]
        return lengua_base, (anotacion is not None), anotacion
    return codigo_lengua, False, None

# Rutas por defecto, resueltas respecto a la ubicación de este script dentro del fork
# del repositorio de Georg Vogeler (github.com/GVogeler/VID). Las FUENTES son los
# ficheros originales del repo, consumidos EN SU SITIO (no se duplican): skos/VID.rdf.xml
# y VID.html (en la raíz del repo). Las SALIDAS se escriben en VID-normalization/salidas/.
# Al resolverse con __file__, los comandos funcionan desde cualquier directorio.
_DIR_SCRIPT = os.path.dirname(os.path.abspath(__file__))   # .../VID/VID-normalization
_DIR_REPO = os.path.dirname(_DIR_SCRIPT)                   # .../VID (raíz del fork)
RUTA_RDF_POR_DEFECTO = os.path.join(_DIR_REPO, "skos", "VID.rdf.xml")
RUTA_HTML_POR_DEFECTO = os.path.join(_DIR_REPO, "VID.html")
RUTA_CSV_POR_DEFECTO = os.path.join(_DIR_SCRIPT, "salidas", "vid_opentheso.csv")
RUTA_INFORME_POR_DEFECTO = os.path.join(_DIR_SCRIPT, "salidas", "informe_verificacion.txt")
RUTA_NO_RESUELTAS_POR_DEFECTO = os.path.join(_DIR_SCRIPT, "salidas", "relaciones_html_no_resueltas.csv")
RUTA_DESCRIPCION_MD_POR_DEFECTO = os.path.join(_DIR_SCRIPT, "salidas", "descripcion_tesauro.md")


# ---------------------------------------------------------------------------
# ESTRUCTURA DE DATOS DE UN CONCEPTO
# ---------------------------------------------------------------------------

class Concepto:
    """Representa un concepto SKOS del VID con toda su información.

    Se usan listas (no conjuntos) para las etiquetas porque el ORDEN importa:
    el primer término de cada lengua será la etiqueta preferente y los demás,
    alternativas. El orden es el del documento RDF original.
    """

    def __init__(self, identificador):
        self.identificador = identificador
        # etiquetas_por_lengua["fr"] = ["support du document", "matiére subjective", ...]
        # Mantiene el orden de aparición; primero las prefLabel del RDF y luego
        # las altLabel de esa misma lengua.
        self.etiquetas_por_lengua = defaultdict(list)
        # etiquetas_variante["fr"] = [("seel", "ancien français"), ...]
        # Variantes regionales/antiguas: SIEMPRE son alternativas (nunca preferentes)
        # y se guardan como (texto_sin_anotar, anotacion) para poder indexarlas por
        # su texto puro y mostrarlas con el paréntesis en el CSV.
        self.etiquetas_variante = defaultdict(list)
        # definiciones_por_lengua["fr"] = ["texto de la definición", ...]
        self.definiciones_por_lengua = defaultdict(list)
        # notas_conservacion["fr"] = ["texto de nota"] -> scopeNote generada para
        # conservar en el PADRE el contenido de sus hijos sin cabecera francesa.
        self.notas_conservacion = defaultdict(list)
        # notas_historicas["fr"] = ["cita..."] -> historyNote con la referencia
        # bibliográfica (página exacta del libro) del concepto.
        self.notas_historicas = defaultdict(list)
        # True si su cabecera francesa fue GENERADA automáticamente (no venía en la
        # fuente). Sirve para el informe y para no tratarla como etiqueta original.
        self.cabecera_generada = False
        # Relaciones por identificador de destino (se guardan sin duplicar,
        # conservando el orden de inserción con un OrderedDict usado como conjunto).
        self.identificadores_broader = OrderedDict()
        self.identificadores_narrower = OrderedDict()
        self.identificadores_related = OrderedDict()
        # Marca si en el RDF venía tipado como esquema (ConceptScheme) en vez de concepto.
        self.es_esquema = False

    def anadir_etiqueta(self, lengua, texto):
        """Añade una etiqueta en una lengua evitando duplicados exactos."""
        texto_limpio = limpiar_texto_en_linea(texto)
        if texto_limpio and texto_limpio not in self.etiquetas_por_lengua[lengua]:
            self.etiquetas_por_lengua[lengua].append(texto_limpio)

    def anadir_etiqueta_variante(self, lengua_base, texto, anotacion):
        """Añade una etiqueta de variante (regional/antigua) a su lengua base.

        Se guarda como par (texto, anotacion). Siempre será alternativa.
        """
        texto_limpio = limpiar_texto_en_linea(texto)
        if texto_limpio and (texto_limpio, anotacion) not in self.etiquetas_variante[lengua_base]:
            self.etiquetas_variante[lengua_base].append((texto_limpio, anotacion))

    def anadir_definicion(self, lengua, texto):
        """Añade una definición normalizando saltos de línea y comillas sueltas."""
        texto_limpio = limpiar_definicion(texto)
        if texto_limpio:
            self.definiciones_por_lengua[lengua].append(texto_limpio)

    def anadir_relacion(self, tipo_relacion, identificador_destino):
        """Registra una relación (broader/narrower/related) hacia otro concepto."""
        if not identificador_destino or identificador_destino == self.identificador:
            return
        destino = {
            "broader": self.identificadores_broader,
            "narrower": self.identificadores_narrower,
            "related": self.identificadores_related,
        }[tipo_relacion]
        destino[identificador_destino] = True  # OrderedDict como conjunto ordenado


# ---------------------------------------------------------------------------
# NORMALIZACIÓN DE TEXTO (para comparar etiquetas con enlaces del HTML)
# ---------------------------------------------------------------------------

def limpiar_texto_en_linea(texto):
    """Limpia una etiqueta: desescapa entidades, colapsa espacios y recorta.

    No altera acentos ni mayúsculas: es el texto que irá tal cual al CSV.
    """
    if texto is None:
        return ""
    texto = modulo_html.unescape(texto)
    texto = texto.replace("\n", " ").replace("\t", " ")
    texto = re.sub(r"\s+", " ", texto).strip()
    return texto


def limpiar_definicion(texto):
    """Limpia una definición conservando el contenido pero quitando ruido.

    - Desescapa entidades HTML.
    - Colapsa saltos de línea y espacios múltiples (el texto original tiene
      cortes de línea en mitad de las palabras por el volcado del PDF; no se
      intentan reparar porque sería arriesgado, solo se unifican los espacios).
    - Quita el asterisco (*) que marca las referencias cruzadas, conservando la
      palabra referenciada.
    - Quita una comilla doble suelta al principio (muchas definiciones del RDF
      empiezan con una comilla de apertura sin cerrar).
    """
    if texto is None:
        return ""
    texto = modulo_html.unescape(texto)
    texto = texto.replace("\n", " ").replace("\t", " ")
    texto = re.sub(r"\s+", " ", texto).strip()
    # Quitar el asterisco de referencia cruzada pegado a una palabra: "*tradition" -> "tradition".
    texto = re.sub(r"(?<!\w)\*(?=\w)", "", texto)
    # Quitar una comilla de apertura huérfana al principio.
    if texto.startswith('"') and texto.count('"') % 2 == 1:
        texto = texto[1:].strip()
    return texto


def normalizar_para_comparar(texto):
    """Normaliza agresivamente un texto para poder COMPARAR etiquetas y enlaces.

    Pasa a minúsculas, elimina acentos/diacríticos, sustituye cualquier carácter
    que no sea letra o cifra por un espacio (esto neutraliza también el carácter
    de reemplazo U+FFFD que aparece por la codificación corrupta de algunos
    enlaces del HTML) y colapsa espacios. El resultado NO se usa para el CSV,
    solo como clave de emparejamiento.
    """
    if texto is None:
        return ""
    texto = modulo_html.unescape(texto)
    texto = unicodedata.normalize("NFD", texto)
    texto = "".join(c for c in texto if unicodedata.category(c) != "Mn")
    texto = texto.lower()
    texto = re.sub(r"[^a-z0-9]+", " ", texto)
    return re.sub(r"\s+", " ", texto).strip()


def singularizar_palabra(palabra):
    """Devuelve una forma singular aproximada de una palabra francesa.

    Sirve para emparejar enlaces en plural ("actes écrits") con etiquetas en
    singular ("acte écrit"). Reglas sencillas del francés:
      -aux -> -al   (chevaux -> cheval)
      -eaux -> -eau (sceaux -> sceau)
      -x final -> se quita
      -s final -> se quita
    Solo se aplica a palabras de más de 3 letras para no destrozar términos cortos.
    """
    if len(palabra) <= 3:
        return palabra
    if palabra.endswith("eaux"):
        return palabra[:-1]        # sceaux -> sceau
    if palabra.endswith("aux"):
        return palabra[:-3] + "al"  # chevaux -> cheval
    if palabra.endswith(("x", "s")):
        return palabra[:-1]
    return palabra


def clave_singular(texto_normalizado):
    """Aplica la singularización palabra a palabra sobre un texto ya normalizado."""
    return " ".join(singularizar_palabra(p) for p in texto_normalizado.split())


# ---------------------------------------------------------------------------
# LECTURA DEL RDF
# ---------------------------------------------------------------------------

def leer_conceptos_desde_rdf(ruta_rdf):
    """Lee el RDF/XML del VID y construye un diccionario id -> Concepto.

    Recorre cada <rdf:Description> y vuelca en el objeto Concepto:
      - prefLabel y altLabel (con su lengua), conservando el orden;
      - definition (con su lengua);
      - broader, narrower, related (resueltos al identificador local del destino).

    Importante: también reconoce el elemento MALFORMADO <skos:re> que aparece una
    vez en el fichero y que en realidad es un <skos:related> truncado; así no se
    pierde esa relación asociativa.
    """
    arbol = ET.parse(ruta_rdf)
    raiz = arbol.getroot()

    conceptos_por_id = OrderedDict()
    metadatos_esquema = {"titulo": "", "creador": "", "nota": ""}

    for descripcion in raiz.findall(ESPACIO_RDF + "Description"):
        uri = descripcion.get(ESPACIO_RDF + "about") or ""
        identificador = identificador_local(uri)
        # Se descartan descripciones con identificador vacío o degenerado (p. ej.
        # un "VID_" suelto sin contenido que aparece en el fichero).
        if not identificador or identificador in ("VID_", "VID"):
            # Si es la cabecera del esquema, se capturan sus metadatos antes de salir.
            tipos = [t.get(ESPACIO_RDF + "resource", "") for t in descripcion.findall(ESPACIO_RDF + "type")]
            if any("ConceptScheme" in t for t in tipos):
                titulo = descripcion.find("{http://purl.org/dc/elements/1.1/}title")
                creador = descripcion.find("{http://purl.org/dc/elements/1.1/}creator")
                nota = descripcion.find(ESPACIO_SKOS + "note")
                metadatos_esquema["titulo"] = (titulo.text or "").strip() if titulo is not None else ""
                metadatos_esquema["creador"] = (creador.text or "").strip() if creador is not None else ""
                metadatos_esquema["nota"] = (nota.text or "").strip() if nota is not None else ""
            continue

        # Determinar si es un ConceptScheme (el tesauro en sí) para excluirlo.
        tipos = [t.get(ESPACIO_RDF + "resource", "") for t in descripcion.findall(ESPACIO_RDF + "type")]
        es_esquema = any("ConceptScheme" in t for t in tipos)
        es_concepto = any(t.endswith("#Concept") for t in tipos)
        if es_esquema and not es_concepto:
            # Es la cabecera del esquema (título, creador...): no es un concepto importable.
            continue

        concepto = conceptos_por_id.get(identificador) or Concepto(identificador)

        # Etiquetas preferentes y alternativas del RDF. Para cada una se resuelve
        # su lengua: si es una variante regional/antigua va a una lista aparte
        # (siempre alternativa, con anotación entre paréntesis); si no, va a la
        # lista normal de su lengua, conservando el orden del documento.
        for etiqueta in (descripcion.findall(ESPACIO_SKOS + "prefLabel")
                         + descripcion.findall(ESPACIO_SKOS + "altLabel")):
            lengua_base, es_variante, anotacion = resolver_lengua(etiqueta.get(ESPACIO_XML_LANG))
            if es_variante:
                concepto.anadir_etiqueta_variante(lengua_base, etiqueta.text, anotacion)
            else:
                concepto.anadir_etiqueta(lengua_base, etiqueta.text)

        # Definiciones.
        for definicion in descripcion.findall(ESPACIO_SKOS + "definition"):
            lengua_base, _, _ = resolver_lengua(definicion.get(ESPACIO_XML_LANG))
            concepto.anadir_definicion(lengua_base, definicion.text)

        # Relaciones jerárquicas y asociativas.
        for broader in descripcion.findall(ESPACIO_SKOS + "broader"):
            concepto.anadir_relacion("broader", identificador_local(broader.get(ESPACIO_RDF + "resource")))
        for narrower in descripcion.findall(ESPACIO_SKOS + "narrower"):
            concepto.anadir_relacion("narrower", identificador_local(narrower.get(ESPACIO_RDF + "resource")))
        for related in descripcion.findall(ESPACIO_SKOS + "related"):
            concepto.anadir_relacion("related", identificador_local(related.get(ESPACIO_RDF + "resource")))
        # Elemento malformado <skos:re> = <skos:related> truncado (aparece 1 vez).
        for related_malformado in descripcion.findall(ESPACIO_SKOS + "re"):
            concepto.anadir_relacion("related", identificador_local(related_malformado.get(ESPACIO_RDF + "resource")))

        conceptos_por_id[identificador] = concepto

    return conceptos_por_id, metadatos_esquema


def identificador_local(uri):
    """Extrae el identificador local de una URI del VID.

    "http://www.cei.lmu.de/VID/#VID_133" -> "VID_133".
    Si no hay almohadilla, devuelve el último segmento o el propio valor.
    """
    if not uri:
        return ""
    if "#" in uri:
        return uri.rsplit("#", 1)[-1]
    return uri.rstrip("/").rsplit("/", 1)[-1]


# ---------------------------------------------------------------------------
# ÍNDICE DE ETIQUETAS FRANCESAS (para resolver los enlaces del HTML a id)
# ---------------------------------------------------------------------------

def construir_indice_etiquetas_francesas(conceptos_por_id):
    """Construye un índice {clave_normalizada -> conjunto de ids} de etiquetas francesas.

    Las referencias cruzadas del HTML se escriben con el término francés (p. ej.
    "*tradition"), así que para resolverlas a un identificador comparamos ese
    texto con todas las etiquetas francesas (preferentes y alternativas).

    Se indexa cada etiqueta por dos claves para tolerar los plurales del HTML:
      - su forma normalizada exacta;
      - su forma singularizada.
    """
    indice_exacto = defaultdict(set)
    indice_singular = defaultdict(set)

    for identificador, concepto in conceptos_por_id.items():
        # Etiquetas francesas "nativas".
        etiquetas_frances = list(concepto.etiquetas_por_lengua.get(LENGUA_PRINCIPAL, []))
        # Variantes del francés (p. ej. francés antiguo): se indexa su texto PURO,
        # sin la anotación entre paréntesis, porque los enlaces del HTML usan el
        # término a secas.
        etiquetas_frances += [texto for texto, _ in concepto.etiquetas_variante.get(LENGUA_PRINCIPAL, [])]
        for etiqueta in etiquetas_frances:
            clave = normalizar_para_comparar(etiqueta)
            if not clave:
                continue
            indice_exacto[clave].add(identificador)
            indice_singular[clave_singular(clave)].add(identificador)

    return indice_exacto, indice_singular


def resolver_texto_a_identificadores(texto_enlace, indice_exacto, indice_singular):
    """Resuelve el texto de un enlace del HTML a uno o varios identificadores.

    Estrategia en cascada (de más fiable a menos):
      1. coincidencia exacta normalizada;
      2. coincidencia por forma singular (plurales);
    Devuelve (conjunto_de_ids, tipo_de_coincidencia) donde tipo es
    "exacta", "singular" o "" si no se resolvió.
    """
    clave = normalizar_para_comparar(texto_enlace)
    if not clave:
        return set(), ""

    if clave in indice_exacto:
        return set(indice_exacto[clave]), "exacta"

    clave_sing = clave_singular(clave)
    if clave_sing in indice_singular:
        return set(indice_singular[clave_sing]), "singular"

    return set(), ""


# ---------------------------------------------------------------------------
# EXTRACCIÓN DE REFERENCIAS CRUZADAS DEL HTML
# ---------------------------------------------------------------------------

# El HTML divide los conceptos con anclas <a name="VID_xxx">; dentro de cada
# bloque, los enlaces hacia /VID/?... con texto que empieza por * son las
# referencias cruzadas (relaciones asociativas) de ese concepto.
#
# LIMITACIÓN CONOCIDA (ver PENDIENTES.md): este patrón reconoce el formato
# ABSOLUTO del HTML local antiguo (`href="https://www.cei.lmu.de/VID/?..."`). La
# fuente actual es el HTML de GitHub, que usa el formato RELATIVO (`href="?..."`),
# así que el modo completo (sin --sin-html) encuentra 0 renvois HOY. Esto es
# intencional: la resolución de los renvios del HTML se tratará a mano más adelante
# (decisión del usuario). Cuando se aborde, hay que adaptar este patrón al formato
# relativo y mapear los renvios numéricos `?N` vía skos:notation.
PATRON_ANCLA_CONCEPTO = re.compile(r'<a name="(VID_[^"]+)">')
PATRON_ENLACE_CRUZADO = re.compile(
    r'<a href="https://www\.cei\.lmu\.de/VID/\?[^"]*">\s*\*?\s*([^<]+?)\s*</a>'
)


def extraer_referencias_cruzadas_html(ruta_html):
    """Extrae, por concepto, la lista de textos de referencia cruzada del HTML.

    Devuelve un diccionario {id_concepto_origen -> [texto1, texto2, ...]} donde
    cada texto es el término francés al que apunta la referencia (sin el *).
    """
    with open(ruta_html, encoding="utf-8", errors="replace") as fichero:
        contenido = fichero.read()

    # Trocear el HTML por anclas de concepto. re.split con grupo de captura
    # devuelve: [basura_inicial, id1, bloque1, id2, bloque2, ...].
    trozos = PATRON_ANCLA_CONCEPTO.split(contenido)

    referencias_por_concepto = OrderedDict()
    for indice in range(1, len(trozos), 2):
        identificador_origen = trozos[indice]
        bloque = trozos[indice + 1] if indice + 1 < len(trozos) else ""
        textos = [m.group(1) for m in PATRON_ENLACE_CRUZADO.finditer(bloque)]
        if textos:
            referencias_por_concepto.setdefault(identificador_origen, []).extend(textos)

    return referencias_por_concepto


# ---------------------------------------------------------------------------
# FUSIÓN DE RELACIONES ASOCIATIVAS (RDF + HTML)
# ---------------------------------------------------------------------------

def fusionar_relaciones_asociativas(conceptos_por_id, referencias_html,
                                    indice_exacto, indice_singular):
    """Añade a cada concepto las relaciones asociativas (related) del HTML.

    El RDF solo conserva una parte de las referencias cruzadas; el HTML las tiene
    casi todas. Aquí resolvemos cada enlace del HTML a identificador(es) y los
    sumamos a las relaciones 'related' del concepto, SIN duplicar las que ya
    estuvieran. La relación se añade en AMBOS sentidos (es simétrica en SKOS).

    Devuelve un informe con: pares añadidos nuevos, enlaces no resueltos y
    enlaces ambiguos (que casan con más de un concepto), para poder auditar.
    """
    informe = {
        "pares_related_rdf_iniciales": contar_pares_related(conceptos_por_id),
        "enlaces_html_total": 0,
        "enlaces_resueltos_exacta": 0,
        "enlaces_resueltos_singular": 0,
        "enlaces_no_resueltos": [],   # (id_origen, texto)
        "enlaces_ambiguos": [],       # (id_origen, texto, [ids])
        "pares_nuevos_anadidos": set(),
    }

    for identificador_origen, textos in referencias_html.items():
        # Solo procesamos referencias de conceptos que existen en el RDF.
        if identificador_origen not in conceptos_por_id:
            continue
        concepto_origen = conceptos_por_id[identificador_origen]

        for texto in textos:
            informe["enlaces_html_total"] += 1
            identificadores_destino, tipo = resolver_texto_a_identificadores(
                texto, indice_exacto, indice_singular
            )

            if not identificadores_destino:
                informe["enlaces_no_resueltos"].append((identificador_origen, texto))
                continue

            if tipo == "exacta":
                informe["enlaces_resueltos_exacta"] += 1
            else:
                informe["enlaces_resueltos_singular"] += 1

            if len(identificadores_destino) > 1:
                informe["enlaces_ambiguos"].append(
                    (identificador_origen, texto, sorted(identificadores_destino))
                )

            for identificador_destino in identificadores_destino:
                if identificador_destino == identificador_origen:
                    continue
                par = frozenset((identificador_origen, identificador_destino))
                ya_existia = identificador_destino in concepto_origen.identificadores_related
                # Añadir en ambos sentidos (relación asociativa simétrica).
                concepto_origen.anadir_relacion("related", identificador_destino)
                if identificador_destino in conceptos_por_id:
                    conceptos_por_id[identificador_destino].anadir_relacion(
                        "related", identificador_origen
                    )
                if not ya_existia:
                    informe["pares_nuevos_anadidos"].add(par)

    informe["pares_related_finales"] = contar_pares_related(conceptos_por_id)
    return informe


def contar_pares_related(conceptos_por_id):
    """Cuenta los pares 'related' no dirigidos (sin duplicar A-B / B-A)."""
    pares = set()
    for identificador, concepto in conceptos_por_id.items():
        for destino in concepto.identificadores_related:
            pares.add(frozenset((identificador, destino)))
    return len(pares)


# ---------------------------------------------------------------------------
# ASIGNACIÓN DE prefLabel / altLabel POR LENGUA
# ---------------------------------------------------------------------------

def asignar_pref_y_alt_por_lengua(concepto):
    """Decide, para cada lengua del concepto, la etiqueta preferente y las alternativas.

    Regla pedida: "el primer término de cada lengua es el preferente y los demás,
    alternativos". Como las etiquetas se guardaron en orden de aparición (primero
    las prefLabel del RDF y luego las altLabel), basta con tomar la primera.

    Esto resuelve dos problemas del VID a la vez:
      - lenguas distintas del francés que en el RDF solo tenían altLabel: ahora su
        primer término pasa a ser prefLabel de esa lengua;
      - conceptos con VARIAS prefLabel en francés (hay 196): solo la primera queda
        como preferente y el resto pasan a alternativas, como exige SKOS/Opentheso.

    Las variantes regionales/antiguas (etiquetas_variante) se añaden SIEMPRE al
    final de las alternativas de su lengua base, con su anotación entre paréntesis.
    Si una lengua solo tiene variantes (ninguna etiqueta "nativa"), la primera
    variante se usa como preferente para que el concepto no quede sin etiqueta.

    Devuelve {lengua: (etiqueta_preferente, [etiquetas_alternativas])}.
    """
    resultado = {}
    lenguas = set(concepto.etiquetas_por_lengua) | set(concepto.etiquetas_variante)
    for lengua in lenguas:
        nativas = list(concepto.etiquetas_por_lengua.get(lengua, []))
        variantes = [formatear_variante(texto, anotacion)
                     for texto, anotacion in concepto.etiquetas_variante.get(lengua, [])]
        todas = nativas + variantes
        if not todas:
            continue
        etiqueta_preferente = todas[0]
        etiquetas_alternativas = todas[1:]
        resultado[lengua] = (etiqueta_preferente, etiquetas_alternativas)
    return resultado


def formatear_variante(texto, anotacion):
    """Compone el texto visible de una variante: 'término (anotación)'."""
    if anotacion:
        return "%s (%s)" % (texto, anotacion)
    return texto


def generar_notas_de_conservacion(conceptos_por_id, ids_sin_cabecera_original):
    """Añade a cada concepto PADRE una nota que concatena a sus hijos sin francés.

    Objetivo: doble conservación. Los conceptos-variante (sub-entradas con sufijo
    -a, -b, -1...) que no tienen cabecera francesa ya se conservan como conceptos
    hijos en la jerarquía (vía broader); ADEMÁS, aquí se vuelca su contenido —id,
    etiquetas por lengua y definición— concatenado en una nota del padre. Así, en
    la interfaz de Opentheso se puede ver de un vistazo toda la riqueza del término
    y decidir qué se conserva como concepto propio y qué se integra en el padre.

    El parámetro ids_sin_cabecera_original es el conjunto de identificadores que
    NO tenían cabecera francesa en la fuente (se calcula ANTES de sintetizar las
    etiquetas "data-a"). Son los hijos que se rescatan en la nota del padre.

    Devuelve el número de notas generadas (para el informe).
    """
    # 1. Construir el mapa padre -> hijos directos a partir de las relaciones broader.
    hijos_por_padre = defaultdict(list)
    for identificador_hijo, concepto_hijo in conceptos_por_id.items():
        for identificador_padre in concepto_hijo.identificadores_broader:
            hijos_por_padre[identificador_padre].append(identificador_hijo)

    # 2. Para cada padre, concatenar los hijos que no tenían cabecera francesa propia.
    notas_generadas = 0
    for identificador_padre, identificadores_hijos in hijos_por_padre.items():
        concepto_padre = conceptos_por_id.get(identificador_padre)
        if concepto_padre is None:
            continue

        fragmentos = []
        for identificador_hijo in identificadores_hijos:
            if identificador_hijo not in ids_sin_cabecera_original:
                continue  # el hijo ya tenía cabecera francesa propia: no hace falta rescatarlo
            concepto_hijo = conceptos_por_id[identificador_hijo]
            etiquetas_hijo = asignar_pref_y_alt_por_lengua(concepto_hijo)
            fragmentos.append(componer_fragmento_hijo(concepto_hijo, etiquetas_hijo))

        if fragmentos:
            nota = "Sous-entrées rattachées à ce terme : " + " | ".join(fragmentos)
            concepto_padre.notas_conservacion[LENGUA_PRINCIPAL].append(nota)
            notas_generadas += 1

    return notas_generadas


def componer_fragmento_hijo(concepto_hijo, etiquetas_hijo):
    """Compone el texto de un hijo para la nota del padre: id, etiquetas y definición."""
    partes = [concepto_hijo.identificador]

    # Etiquetas por lengua (todas las que tenga el hijo).
    etiquetas_texto = []
    for lengua, (preferente, alternativas) in sorted(etiquetas_hijo.items()):
        terminos = [preferente] + list(alternativas)
        etiquetas_texto.append("%s: %s" % (lengua, ", ".join(terminos)))
    if etiquetas_texto:
        partes.append("[" + "; ".join(etiquetas_texto) + "]")

    # Definición francesa del hijo (es lo que da el sentido a la sub-entrada).
    definiciones = concepto_hijo.definiciones_por_lengua.get(LENGUA_PRINCIPAL, [])
    if definiciones:
        partes.append(" ".join(definiciones))

    return " ".join(partes)


# ---------------------------------------------------------------------------
# SÍNTESIS DE CABECERAS PARA LOS CONCEPTOS SIN ETIQUETA FRANCESA
# ---------------------------------------------------------------------------

def identificar_conceptos_sin_cabecera_francesa(conceptos_por_id):
    """Devuelve el conjunto de ids que no tienen ninguna prefLabel francesa propia.

    Se calcula ANTES de sintetizar etiquetas, para saber cuáles son las variantes
    originales (las que luego se rescatan en la nota del padre).
    """
    sin_cabecera = set()
    for identificador, concepto in conceptos_por_id.items():
        etiquetas = asignar_pref_y_alt_por_lengua(concepto)
        if not etiquetas.get(LENGUA_PRINCIPAL, ("", []))[0]:
            sin_cabecera.add(identificador)
    return sin_cabecera


def quitar_sufijo_de_identificador(identificador):
    """Devuelve el id del PADRE quitando el último sufijo de sub-entrada.

    VID_286a    -> VID_286     (sufijo de letras)
    VID_423-2-3 -> VID_423-2   (sufijo -número)
    VID_140     -> None        (no es una sub-entrada)
    """
    if re.search(r"[a-z]$", identificador):
        return re.sub(r"[a-z]+$", "", identificador)
    if re.search(r"-\d+$", identificador):
        return re.sub(r"-\d+$", "", identificador)
    return None


def obtener_marcador_subentrada(identificador, identificador_padre):
    """Extrae el marcador de la sub-entrada (la 'a', 'b', '1'...) respecto al padre.

    VID_286a  sobre VID_286    -> "a"
    VID_423-2-3 sobre VID_423-2 -> "3"
    """
    resto = identificador[len(identificador_padre):]
    return resto.lstrip("-")


def sintetizar_cabecera_desde_definicion(concepto):
    """Compone una cabecera provisional a partir del inicio de la definición francesa.

    Corta en el primer punto, dos puntos o punto y coma, y además limita la longitud
    a LONGITUD_MAXIMA_CABECERA_SINTETIZADA cortando por palabra. Añade la marca
    MARCA_PROVISIONAL para poder localizar y revisar estas cabeceras en Opentheso.
    Devuelve None si el concepto no tiene definición francesa.
    """
    definiciones = concepto.definiciones_por_lengua.get(LENGUA_PRINCIPAL, [])
    if not definiciones:
        return None
    texto = definiciones[0].strip()

    # Cortar en el primer signo que delimita la frase inicial.
    corte = len(texto)
    for signo in (". ", ":", ";"):
        posicion = texto.find(signo)
        if 0 <= posicion < corte:
            corte = posicion
    cabecera = texto[:corte].strip()

    # Limitar la longitud por palabras completas.
    if len(cabecera) > LONGITUD_MAXIMA_CABECERA_SINTETIZADA:
        cabecera = cabecera[:LONGITUD_MAXIMA_CABECERA_SINTETIZADA].rsplit(" ", 1)[0] + "…"

    cabecera = cabecera.strip(" ,;:")
    if not cabecera:
        return None
    return "%s %s" % (cabecera, MARCA_PROVISIONAL)


def limpiar_cabecera_de_padre(etiqueta_padre):
    """Quita la marca provisional de la etiqueta del padre antes de derivar la del hijo."""
    return etiqueta_padre.replace(" " + MARCA_PROVISIONAL, "").strip()


def sintetizar_cabeceras_sin_etiqueta(conceptos_por_id, ids_sin_cabecera):
    """Genera una prefLabel francesa para los conceptos que no la tenían.

    Dos casos (según la decisión del usuario):
      1. Conceptos "sección" (sin padre por sufijo): cabecera tomada del inicio de
         su definición + '(provisional)'.
      2. Sub-entradas (id = id_padre + sufijo) SIN etiqueta propia: cabecera =
         '[étiquette du parent]-a', usando la etiqueta francesa del padre (original o
         ya sintetizada). Los corchetes señalan que el nombre se toma del padre.

    Se procesa en CASCADA (de arriba abajo): primero las secciones, luego las
    sub-entradas repetidamente, de modo que un hijo use la etiqueta de su padre
    aunque la del padre también se haya generado. La etiqueta sintetizada se inserta
    como PRIMER elemento de las etiquetas francesas del concepto (así es su prefLabel).

    Devuelve (nº de secciones nombradas, nº de sub-entradas nombradas).
    """
    def etiqueta_francesa(identificador):
        concepto = conceptos_por_id.get(identificador)
        if concepto is None:
            return ""
        return asignar_pref_y_alt_por_lengua(concepto).get(LENGUA_PRINCIPAL, ("", []))[0]

    def asignar_cabecera(concepto, texto):
        concepto.etiquetas_por_lengua[LENGUA_PRINCIPAL].insert(0, texto)
        concepto.cabecera_generada = True

    pendientes = set(ids_sin_cabecera)
    secciones_nombradas = 0
    subentradas_nombradas = 0

    # Caso 1: conceptos "sección" (no son sub-entrada de un padre existente).
    for identificador in list(pendientes):
        padre = quitar_sufijo_de_identificador(identificador)
        if padre is None or padre not in conceptos_por_id:
            concepto = conceptos_por_id[identificador]
            cabecera = sintetizar_cabecera_desde_definicion(concepto)
            if cabecera:
                asignar_cabecera(concepto, cabecera)
                secciones_nombradas += 1
            pendientes.discard(identificador)

    # Caso 2: sub-entradas, en pasadas sucesivas hasta que no cambie nada.
    hubo_cambios = True
    while hubo_cambios and pendientes:
        hubo_cambios = False
        for identificador in list(pendientes):
            padre = quitar_sufijo_de_identificador(identificador)
            etiqueta_padre = etiqueta_francesa(padre) if padre else ""
            if etiqueta_padre:
                marcador = obtener_marcador_subentrada(identificador, padre)
                etiqueta_padre_limpia = limpiar_cabecera_de_padre(etiqueta_padre)
                if etiqueta_padre_limpia.startswith("["):
                    # El padre ya es un marcador '[X]-c'; encadenamos: '[X]-c-1'
                    # (evita corchetes dobles en sub-entradas anidadas sin etiqueta).
                    texto = "%s%s%s" % (etiqueta_padre_limpia, SEPARADOR_SUBENTRADA, marcador)
                else:
                    texto = "[%s]%s%s" % (etiqueta_padre_limpia, SEPARADOR_SUBENTRADA, marcador)
                asignar_cabecera(conceptos_por_id[identificador], texto)
                subentradas_nombradas += 1
                pendientes.discard(identificador)
                hubo_cambios = True

    # Caso 3 (resto): sub-entradas cuyo padre nunca obtuvo etiqueta -> desde su
    # propia definición, como provisional.
    for identificador in list(pendientes):
        concepto = conceptos_por_id[identificador]
        cabecera = sintetizar_cabecera_desde_definicion(concepto)
        if cabecera:
            asignar_cabecera(concepto, cabecera)
            secciones_nombradas += 1
            pendientes.discard(identificador)

    return secciones_nombradas, subentradas_nombradas


def marcar_subentradas_identicas_al_padre(conceptos_por_id):
    """Añade el marcador de letra a las sub-entradas cuya prefLabel francesa es
    IDÉNTICA a la de su padre (p. ej. VID_44a 'chirographe' bajo VID_44 'chirographe').

    En el HTML estas sub-entradas no tienen encabezado propio (son el punto 'a./b.'
    del padre), pero el RDF les asignó por error la etiqueta del padre. Para evitar la
    colisión padre-hijo, la prefLabel pasa a '<etiqueta>-a' (decisión del usuario).
    El resto de etiquetas francesas del concepto se conservan como alternativas.

    Devuelve el número de sub-entradas renombradas.
    """
    renombradas = 0
    for identificador, concepto in conceptos_por_id.items():
        identificador_padre = quitar_sufijo_de_identificador(identificador)
        if identificador_padre is None or identificador_padre not in conceptos_por_id:
            continue
        etiquetas_hijo = concepto.etiquetas_por_lengua.get(LENGUA_PRINCIPAL)
        if not etiquetas_hijo:
            continue
        pref_hijo = etiquetas_hijo[0]
        padre = conceptos_por_id[identificador_padre]
        pref_padre = asignar_pref_y_alt_por_lengua(padre).get(LENGUA_PRINCIPAL, ("", []))[0]
        if pref_hijo and pref_padre and pref_hijo.strip() == pref_padre.strip():
            marcador = obtener_marcador_subentrada(identificador, identificador_padre)
            etiquetas_hijo[0] = "%s%s%s" % (pref_hijo, SEPARADOR_SUBENTRADA, marcador)
            renombradas += 1
    return renombradas


# ---------------------------------------------------------------------------
# NOTA BIBLIOGRÁFICA (historyNote) CON LA PÁGINA EXACTA DEL LIBRO
# ---------------------------------------------------------------------------

# En el HTML, el número de página aparece como "(p. 45)" dentro del bloque de cada
# concepto. Se toma la PRIMERA página que aparece en el bloque del concepto.
PATRON_PAGINA_HTML = re.compile(r"\(\s*p\.?\s*([0-9]+)")


def extraer_paginas_desde_html(ruta_html):
    """Devuelve un diccionario {id_concepto -> número de página} leído del HTML."""
    with open(ruta_html, encoding="utf-8", errors="replace") as fichero:
        contenido = fichero.read()

    trozos = PATRON_ANCLA_CONCEPTO.split(contenido)
    paginas_por_concepto = {}
    for indice in range(1, len(trozos), 2):
        identificador = trozos[indice]
        bloque = trozos[indice + 1] if indice + 1 < len(trozos) else ""
        coincidencia = PATRON_PAGINA_HTML.search(bloque)
        if coincidencia and identificador not in paginas_por_concepto:
            paginas_por_concepto[identificador] = coincidencia.group(1)
    return paginas_por_concepto


def generar_notas_historicas(conceptos_por_id, paginas_por_concepto):
    """Añade a cada concepto una historyNote con la cita bibliográfica y la página.

    Formato: "<CITA_BIBLIOGRAFICA_BASE>, p. 45." Si el concepto no tiene página
    conocida, se añade la cita sin página. Devuelve el nº de notas con página.
    """
    notas_con_pagina = 0
    for identificador, concepto in conceptos_por_id.items():
        pagina = paginas_por_concepto.get(identificador)
        if pagina:
            nota = "%s, p. %s." % (CITA_BIBLIOGRAFICA_BASE, pagina)
            notas_con_pagina += 1
        else:
            nota = "%s." % CITA_BIBLIOGRAFICA_BASE
        concepto.notas_historicas[LENGUA_PRINCIPAL].append(nota)
    return notas_con_pagina


# ---------------------------------------------------------------------------
# EXTRACCIÓN DE "DIPLOMATIQUE" (RAÍZ) A UN FICHERO MARKDOWN
# ---------------------------------------------------------------------------

def extraer_diplomatique_y_reordenar_raices(conceptos_por_id):
    """Saca el concepto raíz 'Diplomatique' del conjunto y recoloca a sus hijos.

    'Diplomatique' (VID_0) no es un concepto sino el asunto global del tesauro. Se
    elimina del diccionario de conceptos y los que colgaban de él (los 9 TOC) pasan
    a ser conceptos de primer nivel (se les quita ese broader).

    Devuelve el objeto Concepto de 'Diplomatique' (o None si no existía).
    """
    diplomatique = conceptos_por_id.pop(IDENTIFICADOR_DIPLOMATIQUE, None)

    for concepto in conceptos_por_id.values():
        if IDENTIFICADOR_DIPLOMATIQUE in concepto.identificadores_broader:
            del concepto.identificadores_broader[IDENTIFICADOR_DIPLOMATIQUE]

    return diplomatique


def escribir_descripcion_tesauro_md(metadatos_esquema, diplomatique, ruta_md):
    """Escribe un Markdown con la descripción del tesauro para pegar en Opentheso."""
    titulo = metadatos_esquema.get("titulo") or "Vocabulaire international de diplomatique"
    creador = metadatos_esquema.get("creador") or ""
    nota = metadatos_esquema.get("nota") or ""

    etiqueta_raiz = ""
    if diplomatique is not None:
        etiqueta_raiz = asignar_pref_y_alt_por_lengua(diplomatique).get(LENGUA_PRINCIPAL, ("", []))[0]

    lineas = []
    lineas.append("# %s" % titulo)
    lineas.append("")
    if creador:
        lineas.append("**Auteur :** %s" % creador)
        lineas.append("")
    if etiqueta_raiz:
        lineas.append("**Domaine :** %s" % etiqueta_raiz)
        lineas.append("")
    lineas.append("## Description")
    lineas.append("")
    if nota:
        lineas.append(nota)
        lineas.append("")
    lineas.append("## Référence bibliographique")
    lineas.append("")
    lineas.append(CITA_BIBLIOGRAFICA_BASE + ".")
    lineas.append("")

    with open(ruta_md, "w", encoding="utf-8") as fichero:
        fichero.write("\n".join(lineas) + "\n")


# ---------------------------------------------------------------------------
# ORDEN JERÁRQUICO (TOPOLÓGICO) DE LOS CONCEPTOS PARA LA IMPORTACIÓN
# ---------------------------------------------------------------------------

def ordenar_conceptos_jerarquicamente(conceptos_por_id):
    """Devuelve la lista de identificadores ordenada con los PADRES antes que los hijos.

    Opentheso necesita que, al importar, el concepto padre (broader) ya exista. Por
    eso se hace un recorrido en anchura desde las raíces (conceptos sin broader
    dentro del conjunto) hacia abajo. El orden original se conserva como desempate.
    """
    # Mapa padre -> hijos (solo broader que apunten a conceptos existentes).
    hijos_por_padre = defaultdict(list)
    tiene_padre_valido = {}
    for identificador, concepto in conceptos_por_id.items():
        padres_validos = [p for p in concepto.identificadores_broader if p in conceptos_por_id]
        tiene_padre_valido[identificador] = bool(padres_validos)
        for padre in padres_validos:
            hijos_por_padre[padre].append(identificador)

    # Raíces: conceptos sin ningún broader válido dentro del conjunto.
    orden = []
    visitados = set()
    cola = [i for i in conceptos_por_id if not tiene_padre_valido[i]]

    while cola:
        identificador = cola.pop(0)
        if identificador in visitados:
            continue
        visitados.add(identificador)
        orden.append(identificador)
        cola.extend(hijos_por_padre.get(identificador, []))

    # Por seguridad, añadir al final cualquier concepto no alcanzado (ciclos, etc.).
    for identificador in conceptos_por_id:
        if identificador not in visitados:
            orden.append(identificador)

    return orden


def determinar_lenguas_presentes(conceptos_por_id):
    """Devuelve la lista ordenada de todas las lenguas que aparecen en el vocabulario.

    Se usa para generar las columnas del CSV. El francés va primero (lengua
    principal) y el resto por frecuencia de uso descendente, para que el fichero
    resulte legible.
    """
    frecuencia_lenguas = defaultdict(int)
    for concepto in conceptos_por_id.values():
        for lengua, etiquetas in concepto.etiquetas_por_lengua.items():
            frecuencia_lenguas[lengua] += len(etiquetas)
        for lengua, variantes in concepto.etiquetas_variante.items():
            frecuencia_lenguas[lengua] += len(variantes)

    lenguas = sorted(
        frecuencia_lenguas,
        key=lambda l: (l != LENGUA_PRINCIPAL, -frecuencia_lenguas[l], l),
    )
    return lenguas


# ---------------------------------------------------------------------------
# ESCRITURA DEL CSV DE OPENTHESO
# ---------------------------------------------------------------------------

def determinar_lenguas_con(conceptos_por_id, nombre_atributo):
    """Devuelve el conjunto de lenguas presentes en un atributo tipo dict-por-lengua."""
    lenguas = set()
    for concepto in conceptos_por_id.values():
        lenguas.update(getattr(concepto, nombre_atributo).keys())
    return lenguas


def calcular_notation(identificador):
    """Devuelve la notación (número de entrada del tesauro de origen) del concepto.

    Es la numeración arbitraria del VID tal como aparece en el HTML ("No. 385"):
    el identificador sin el prefijo 'VID_', p. ej. 'VID_385' -> '385',
    'VID_402a' -> '402a', 'VID_423-2-3' -> '423-2-3'. Sirve para localizar y
    emparejar términos al tratar a mano las relaciones del HTML. Las secciones
    artificiales (VID_TOC_*) no son entradas del libro y no llevan notación.
    """
    if identificador.startswith("VID_TOC_"):
        return ""
    if identificador.startswith("VID_"):
        return identificador[len("VID_"):]
    return identificador


def construir_cabeceras(lenguas, lenguas_con_definicion, lenguas_con_nota, lenguas_con_historia):
    """Construye la fila de cabeceras del CSV según el formato de Opentheso."""
    cabeceras = ["URI", "rdf:type", "skos:notation"]
    for lengua in lenguas:
        cabeceras.append("skos:prefLabel@" + lengua)
    for lengua in lenguas:
        cabeceras.append("skos:altLabel@" + lengua)
    for lengua in lenguas:
        if lengua in lenguas_con_definicion:
            cabeceras.append("skos:definition@" + lengua)
    for lengua in lenguas:
        if lengua in lenguas_con_nota:
            cabeceras.append("skos:scopeNote@" + lengua)
    for lengua in lenguas:
        if lengua in lenguas_con_historia:
            cabeceras.append("skos:historyNote@" + lengua)
    cabeceras += ["skos:broader", "skos:narrower", "skos:related", "skos:exactMatch"]
    return cabeceras


def escribir_csv_opentheso(conceptos_por_id, lenguas, ruta_csv, orden_identificadores=None):
    """Escribe el CSV final listo para importar en Opentheso.

    Una fila por concepto, en el ORDEN indicado por orden_identificadores (padres
    antes que hijos); si no se da, en el orden del diccionario. Los valores múltiples
    (altLabel, broader, narrower, related) se unen con "##". Codificación UTF-8. Las
    comillas y comas internas las gestiona el módulo csv automáticamente.
    """
    lenguas_con_definicion = determinar_lenguas_con(conceptos_por_id, "definiciones_por_lengua")
    lenguas_con_nota = determinar_lenguas_con(conceptos_por_id, "notas_conservacion")
    lenguas_con_historia = determinar_lenguas_con(conceptos_por_id, "notas_historicas")
    cabeceras = construir_cabeceras(lenguas, lenguas_con_definicion, lenguas_con_nota, lenguas_con_historia)

    if orden_identificadores is None:
        orden_identificadores = list(conceptos_por_id.keys())

    with open(ruta_csv, "w", encoding="utf-8", newline="") as fichero:
        escritor = csv.writer(fichero, delimiter=SEPARADOR_CAMPOS_CSV, quoting=csv.QUOTE_MINIMAL)
        escritor.writerow(cabeceras)

        for identificador in orden_identificadores:
            concepto = conceptos_por_id[identificador]
            etiquetas_por_lengua = asignar_pref_y_alt_por_lengua(concepto)

            fila = [identificador, "skos:Concept", calcular_notation(identificador)]

            # Columnas prefLabel por lengua.
            for lengua in lenguas:
                preferente = etiquetas_por_lengua.get(lengua, ("", []))[0]
                fila.append(preferente)

            # Columnas altLabel por lengua (valores múltiples con ##).
            for lengua in lenguas:
                alternativas = etiquetas_por_lengua.get(lengua, ("", []))[1]
                fila.append(SEPARADOR_VALORES_MULTIPLES.join(alternativas))

            # Columnas definition por lengua (solo las lenguas que tienen definiciones).
            for lengua in lenguas:
                if lengua in lenguas_con_definicion:
                    definiciones = concepto.definiciones_por_lengua.get(lengua, [])
                    fila.append(SEPARADOR_VALORES_MULTIPLES.join(definiciones))

            # Columnas scopeNote por lengua (notas de conservación de hijos sin francés).
            for lengua in lenguas:
                if lengua in lenguas_con_nota:
                    notas = concepto.notas_conservacion.get(lengua, [])
                    fila.append(SEPARADOR_VALORES_MULTIPLES.join(notas))

            # Columnas historyNote por lengua (cita bibliográfica con la página).
            for lengua in lenguas:
                if lengua in lenguas_con_historia:
                    historicas = concepto.notas_historicas.get(lengua, [])
                    fila.append(SEPARADOR_VALORES_MULTIPLES.join(historicas))

            # Relaciones (por identificador).
            fila.append(SEPARADOR_VALORES_MULTIPLES.join(concepto.identificadores_broader))
            fila.append(SEPARADOR_VALORES_MULTIPLES.join(concepto.identificadores_narrower))
            fila.append(SEPARADOR_VALORES_MULTIPLES.join(concepto.identificadores_related))

            # Enlace externo al recurso original del VID en línea (skos:exactMatch).
            fila.append(URL_BASE_CONCEPTO_VID + identificador)

            escritor.writerow(fila)


# ---------------------------------------------------------------------------
# INFORMES DE VERIFICACIÓN (para comprobar que no se pierde información)
# ---------------------------------------------------------------------------

def escribir_informe_verificacion(conceptos_por_id, lenguas, informe_fusion,
                                   ruta_informe, info_extra=None):
    """Escribe un informe de texto con el recuento de todo lo conservado."""
    info_extra = info_extra or {}
    total_conceptos = len(conceptos_por_id)
    total_pref = 0
    total_alt = 0
    total_definiciones = 0
    total_broader = 0
    total_narrower = 0
    total_related = 0
    total_notas = 0
    total_historicas = 0
    total_cabeceras_generadas = 0
    conceptos_sin_frances = []

    for identificador, concepto in conceptos_por_id.items():
        etiquetas = asignar_pref_y_alt_por_lengua(concepto)
        for lengua, (preferente, alternativas) in etiquetas.items():
            if preferente:
                total_pref += 1
            total_alt += len(alternativas)
        total_definiciones += sum(len(v) for v in concepto.definiciones_por_lengua.values())
        total_broader += len(concepto.identificadores_broader)
        total_narrower += len(concepto.identificadores_narrower)
        total_related += len(concepto.identificadores_related)
        total_notas += sum(len(v) for v in concepto.notas_conservacion.values())
        total_historicas += sum(len(v) for v in concepto.notas_historicas.values())
        if concepto.cabecera_generada:
            total_cabeceras_generadas += 1
        # Un concepto queda "sin francés" si tras asignar pref/alt no tiene
        # ninguna etiqueta preferente en la lengua principal.
        if not etiquetas.get(LENGUA_PRINCIPAL, ("", []))[0]:
            conceptos_sin_frances.append(identificador)

    lineas = []
    lineas.append("INFORME DE VERIFICACIÓN - Importación VID -> Opentheso")
    lineas.append("=" * 60)
    lineas.append("")
    lineas.append("CONCEPTOS")
    lineas.append("  Total de conceptos exportados: %d" % total_conceptos)
    lineas.append("  Cabeceras francesas GENERADAS automáticamente: %d" % total_cabeceras_generadas)
    lineas.append("    (%d venían sin cabecera francesa en la fuente)" % info_extra.get("sin_cabecera_original", 0))
    lineas.append("  Conceptos que AÚN quedan sin etiqueta francesa: %d" % len(conceptos_sin_frances))
    if conceptos_sin_frances:
        lineas.append("    -> " + ", ".join(conceptos_sin_frances[:40]))
    lineas.append("  Notas de conservación generadas en padres (scopeNote@fr): %d" % total_notas)
    lineas.append("  Notas históricas (cita bibliográfica, historyNote@fr): %d" % total_historicas)
    if "diplomatique_extraido" in info_extra:
        lineas.append("  'Diplomatique' (VID_0) extraído a Markdown: %s" % ("sí" if info_extra["diplomatique_extraido"] else "no"))
    lineas.append("")
    lineas.append("ETIQUETAS (tras asignar pref/alt por lengua)")
    lineas.append("  Lenguas detectadas (%d): %s" % (len(lenguas), ", ".join(lenguas)))
    lineas.append("  Total prefLabel (una por lengua y concepto): %d" % total_pref)
    lineas.append("  Total altLabel: %d" % total_alt)
    lineas.append("  Total definiciones: %d" % total_definiciones)
    lineas.append("")
    lineas.append("RELACIONES")
    lineas.append("  broader (jerárquicas): %d" % total_broader)
    lineas.append("  narrower (jerárquicas): %d" % total_narrower)
    lineas.append("  related (asociativas, RDF + HTML): %d" % total_related)
    lineas.append("")
    lineas.append("FUSIÓN DE RELACIONES ASOCIATIVAS (RDF + HTML)")
    lineas.append("  Pares related solo del RDF (inicio): %d" % informe_fusion["pares_related_rdf_iniciales"])
    lineas.append("  Enlaces cruzados encontrados en el HTML: %d" % informe_fusion["enlaces_html_total"])
    lineas.append("  Enlaces resueltos por coincidencia exacta: %d" % informe_fusion["enlaces_resueltos_exacta"])
    lineas.append("  Enlaces resueltos por forma singular: %d" % informe_fusion["enlaces_resueltos_singular"])
    lineas.append("  Enlaces NO resueltos (ver CSV aparte): %d" % len(informe_fusion["enlaces_no_resueltos"]))
    lineas.append("  Enlaces ambiguos (>1 destino posible): %d" % len(informe_fusion["enlaces_ambiguos"]))
    lineas.append("  Pares related NUEVOS aportados por el HTML: %d" % len(informe_fusion["pares_nuevos_anadidos"]))
    lineas.append("  Pares related totales (no dirigidos, final): %d" % informe_fusion["pares_related_finales"])
    lineas.append("")

    with open(ruta_informe, "w", encoding="utf-8") as fichero:
        fichero.write("\n".join(lineas) + "\n")

    return "\n".join(lineas)


def escribir_relaciones_no_resueltas(informe_fusion, ruta_csv_no_resueltas):
    """Guarda en un CSV los enlaces del HTML que no se pudieron resolver a id.

    Así el usuario puede revisarlos manualmente y decidir si añade esas
    relaciones a mano; no se pierde la pista de ninguna.
    """
    with open(ruta_csv_no_resueltas, "w", encoding="utf-8", newline="") as fichero:
        escritor = csv.writer(fichero)
        escritor.writerow(["tipo", "id_concepto_origen", "texto_enlace", "destinos_posibles"])
        for identificador_origen, texto in informe_fusion["enlaces_no_resueltos"]:
            escritor.writerow(["no_resuelto", identificador_origen, texto, ""])
        for identificador_origen, texto, destinos in informe_fusion["enlaces_ambiguos"]:
            escritor.writerow(["ambiguo", identificador_origen, texto, " / ".join(destinos)])


# ---------------------------------------------------------------------------
# PROGRAMA PRINCIPAL
# ---------------------------------------------------------------------------

def analizar_argumentos():
    """Define y lee los argumentos de la línea de comandos."""
    analizador = argparse.ArgumentParser(
        description="Genera un CSV de Opentheso a partir del VID (RDF + HTML)."
    )
    analizador.add_argument("--rdf", default=RUTA_RDF_POR_DEFECTO, help="Ruta del fichero RDF/XML del VID.")
    analizador.add_argument("--html", default=RUTA_HTML_POR_DEFECTO, help="Ruta de la página HTML del VID.")
    analizador.add_argument("--salida", default=RUTA_CSV_POR_DEFECTO, help="Ruta del CSV de salida.")
    analizador.add_argument("--informe", default=RUTA_INFORME_POR_DEFECTO, help="Ruta del informe de verificación.")
    analizador.add_argument("--no-resueltas", default=RUTA_NO_RESUELTAS_POR_DEFECTO, help="CSV de enlaces no resueltos.")
    analizador.add_argument("--descripcion-md", default=RUTA_DESCRIPCION_MD_POR_DEFECTO,
                            help="Markdown con la descripción del tesauro ('Diplomatique').")
    analizador.add_argument("--sin-html", action="store_true",
                            help="No fusionar con el HTML (usar solo el RDF).")
    analizador.add_argument("--sin-notas", action="store_true",
                            help="No generar las notas de conservación (scopeNote) en los padres.")
    analizador.add_argument("--sin-sintesis", action="store_true",
                            help="No sintetizar cabeceras para los conceptos sin etiqueta francesa.")
    analizador.add_argument("--mantener-diplomatique", action="store_true",
                            help="No extraer 'Diplomatique' (VID_0); dejarlo como concepto en el CSV.")
    return analizador.parse_args()


def aplicar_broader_manual(conceptos_por_id):
    """Asigna el broader manual de BROADER_MANUAL a las sub-entradas huérfanas.

    Solo actúa si el concepto y el padre existen y si el concepto NO tiene ya un
    broader, para no pisar relaciones reales de la fuente. Devuelve cuántas
    asignaciones se aplicaron. Evita que estas sub-entradas (cuyo id base no existe
    en el VID) aparezcan sueltas como conceptos de primer nivel.
    """
    asignaciones_aplicadas = 0
    for identificador_huerfano, identificador_padre in BROADER_MANUAL.items():
        concepto = conceptos_por_id.get(identificador_huerfano)
        if concepto is None or identificador_padre not in conceptos_por_id:
            continue
        if concepto.identificadores_broader:
            continue
        concepto.anadir_relacion("broader", identificador_padre)
        asignaciones_aplicadas += 1
    return asignaciones_aplicadas


def main():
    argumentos = analizar_argumentos()

    print("1/8  Leyendo el RDF: %s" % argumentos.rdf)
    conceptos_por_id, metadatos_esquema = leer_conceptos_desde_rdf(argumentos.rdf)
    print("     -> %d conceptos leídos." % len(conceptos_por_id))

    rescatados = aplicar_broader_manual(conceptos_por_id)
    if rescatados:
        print("     -> %d sub-entradas huérfanas recolocadas (broader manual)." % rescatados)

    informe_fusion = {
        "pares_related_rdf_iniciales": contar_pares_related(conceptos_por_id),
        "enlaces_html_total": 0, "enlaces_resueltos_exacta": 0,
        "enlaces_resueltos_singular": 0, "enlaces_no_resueltos": [],
        "enlaces_ambiguos": [], "pares_nuevos_anadidos": set(),
        "pares_related_finales": contar_pares_related(conceptos_por_id),
    }

    if not argumentos.sin_html:
        print("2/8  Indexando etiquetas francesas para resolver el HTML...")
        indice_exacto, indice_singular = construir_indice_etiquetas_francesas(conceptos_por_id)
        print("3/8  Leyendo referencias cruzadas del HTML...")
        referencias_html = extraer_referencias_cruzadas_html(argumentos.html)
        print("4/8  Fusionando relaciones asociativas (RDF + HTML)...")
        informe_fusion = fusionar_relaciones_asociativas(
            conceptos_por_id, referencias_html, indice_exacto, indice_singular
        )
        print("     -> %d pares 'related' nuevos aportados por el HTML."
              % len(informe_fusion["pares_nuevos_anadidos"]))
    else:
        print("2-4/8  (omitido: --sin-html, se usa solo el RDF)")

    # Conjunto de conceptos que NO tenían cabecera francesa en la fuente (se calcula
    # ANTES de sintetizar, para saber cuáles rescatar en la nota del padre).
    ids_sin_cabecera_original = identificar_conceptos_sin_cabecera_francesa(conceptos_por_id)

    if not argumentos.sin_sintesis:
        print("5/8  Sintetizando cabeceras 'data-a' para los conceptos sin etiqueta...")
        secciones, subentradas = sintetizar_cabeceras_sin_etiqueta(
            conceptos_por_id, ids_sin_cabecera_original
        )
        print("     -> %d secciones (provisional) + %d sub-entradas nombradas."
              % (secciones, subentradas))
        duplicadas = marcar_subentradas_identicas_al_padre(conceptos_por_id)
        print("     -> %d sub-entradas con etiqueta idéntica al padre marcadas con su letra."
              % duplicadas)

    if not argumentos.sin_notas:
        print("6/8  Generando notas de conservación en los conceptos padre...")
        notas = generar_notas_de_conservacion(conceptos_por_id, ids_sin_cabecera_original)
        print("     -> %d notas de conservación generadas." % notas)

    print("7/8  Extrayendo páginas del HTML y generando notas históricas (citas)...")
    paginas_por_concepto = extraer_paginas_desde_html(argumentos.html)
    notas_historicas = generar_notas_historicas(conceptos_por_id, paginas_por_concepto)
    print("     -> %d notas históricas con página." % notas_historicas)

    # Extraer 'Diplomatique' (VID_0) a Markdown y recolocar sus hijos como raíces.
    diplomatique = None
    if not argumentos.mantener_diplomatique:
        diplomatique = extraer_diplomatique_y_reordenar_raices(conceptos_por_id)
        escribir_descripcion_tesauro_md(metadatos_esquema, diplomatique, argumentos.descripcion_md)

    print("8/8  Ordenando jerárquicamente y escribiendo CSV e informes...")
    lenguas = determinar_lenguas_presentes(conceptos_por_id)
    orden_identificadores = ordenar_conceptos_jerarquicamente(conceptos_por_id)
    escribir_csv_opentheso(conceptos_por_id, lenguas, argumentos.salida, orden_identificadores)
    info_extra = {
        "sin_cabecera_original": len(ids_sin_cabecera_original),
        "diplomatique_extraido": diplomatique is not None,
    }
    texto_informe = escribir_informe_verificacion(
        conceptos_por_id, lenguas, informe_fusion, argumentos.informe, info_extra
    )
    escribir_relaciones_no_resueltas(informe_fusion, argumentos.no_resueltas)

    print("\n" + texto_informe)
    print("\nFicheros generados:")
    print("  - CSV Opentheso:          %s" % argumentos.salida)
    print("  - Descripción tesauro MD: %s" % (argumentos.descripcion_md if not argumentos.mantener_diplomatique else "(no generado)"))
    print("  - Informe verificación:   %s" % argumentos.informe)
    print("  - Enlaces no resueltos:   %s" % argumentos.no_resueltas)


if __name__ == "__main__":
    sys.exit(main())
