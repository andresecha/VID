# Export SKOS de Opentheso

`VID_opentheso_export.rdf` es el **export SKOS/RDF generado por Opentheso** del tesauro
propuesto, una vez importado nuestro CSV (`../salidas/vid_opentheso.csv`) en la instancia
`opentheso.huma-num.fr` (esquema `idt=VID`).

- 1106 conceptos · 1 `skos:ConceptScheme` · 15 lenguas.
- Nombre original del export de Opentheso:
  «Vocabulaire international de diplomatique — version SKOS (proposition)_VID.rdf»
  (renombrado aquí a un nombre sin espacios).

## Importante: no confundir con las fuentes

Este fichero es un **resultado**, no una fuente. Lo produjo **Opentheso**, por lo que usa
sus propios espacios de nombres (`opentheso:`, `iso-thes:`), identificadores propios y un
`ConceptScheme` con URI de la instancia (`.../?idt=VID`). Es distinto de:

- `../../skos/VID.rdf.xml` — el RDF **original de Georg Vogeler** (una de las fuentes).
- `../salidas/vid_opentheso.csv` — el CSV que **generamos** nosotros para la importación.

Flujo completo: fuentes (RDF + HTML de Vogeler) → `generar_csv_opentheso.py` → CSV →
importación en Opentheso → **este export**. Es una instantánea; para regenerarlo, se
reimporta el CSV y se vuelve a exportar desde Opentheso.
