# Topics on econometrics and causal inference

Use the chapter filenames and order in `_quarto.yml`. Check the README and
the dated entries in CHANGELOG.md before changing an example. Keep the
question, assumptions, calculation and interpretation together. Distinguish
population quantities, realized effects, fitted targets and simulation error.

Run `quarto render` for the full HTML and PDF book. Pass only one chapter
filename to a partial render. GitHub Pages serves the checked-in `_book/`
directory. Include both output formats and the matching `_freeze/` files
when publishing a revision. Check that the chapter hashes in the HTML
and TeX execution records match the sources. Inspect the tables, figures,
equation references and rendered math in both formats.

Several Stata chunks use Statamarkdown's `collectcode`. A cached first
chunk can leave a later chunk without its setup. If the Stata code changes,
rerun the whole chain with a fresh chapter cache. Check for a stale generated
`profile.do` before rendering. Inspect every Stata output for missing
results and return codes. Keep the original order of commands when
reproducing fits that use the random number stream.

A cached R chunk may restore objects without registering their methods.
Load packages needed by new downstream calls in an uncached setup chunk.
Keep the archived input files, including the incremental-effects results
and the frengression replication table. Report new random draws separately
from the saved ones.
