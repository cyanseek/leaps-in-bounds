# Leaps in Bounds

### Repository of progress on mathematical unknowns

This is a collaborative effort to compile data on historical progress on solved and unsolved mathematical constants. The focus is on quantitative updates, such as the lower and upper bounds on their values.

This site provides browsing, visualizations, and access to the structured data for other uses.

[leapsinbounds.org](https://leapsinbounds.org)

## Data Organization

The hand-edited data is in three directories, one for what is tracked and two for the records of bounds on it:

- `constants/`: The families of constants tracked (`families.yml`), the MSC2020 category each is listed under (`categories.yml`), and optional metadata for individual constants such as images (`constants.yml`). See [constants/README.md](constants/README.md) for how to add constants.
- `literature/`: Bounds from the literature, one CSV file per family in `literature/bounds/`, and the sources they cite (`sources.yml`). See [literature/README.md](literature/README.md) for how to add them.
- `certificates/`: Bounds with evidence checked here (see [Discovery and Evidence](#discovery-and-evidence) below).

The build turns these into two generated layers, neither of which is committed:

- `_data/`: The processed, Jekyll-consumable dataset. `scripts/build.sh` copies `literature/sources.yml` and `constants/categories.yml` here, then `scripts/process_data.py` generates `_data/constants.yml`, `_data/families.yml`, `_data/updates.yml`, `_data/history.yml`, `_data/discoveries.yml`, `_data/contributors.yml` (with `_data/contributor_items.yml`), `_data/certificates.yml`, `_data/unverified_bounds.yml`, and `_data/open_targets.yml` by expanding families into constants, assigning dates, merging bounds from the literature and certificates into each constant's history, computing stats, and attaching images/metadata. `scripts/generate_pages.py` then writes a page for each constant (`pages/constants/`) and each contributor (`pages/contributors/`), each family's table (`_includes/constant_tables/`), and the constants' hover cards (`assets/generated/`). Jekyll reads `_data/` directly for rendering.
- `data/`: The public export layer for downloads. `scripts/convert_data.py` converts `_data/` into YAML/JSON/CSV/TSV in `data/` and flattens nested fields for tabular formats.

In short: edit `constants/`, `literature/` or `certificates/` → run the build/test scripts → `_data/` powers the site → `data/` powers downloads.

## Discovery and Evidence

Each constant has a history of bounds, each improving on the ones before. Two things are recorded for each bound:

- **Discovery:** the first record of it, with its date and who it's credited to. That's a source from the literature (a row in `literature/bounds/` citing it), or a certificate submitted here when no earlier record has a bound as strong.
- **Best evidence:** the strongest support for it, which can improve over time. A certificate whose evidence has been checked here is **verified**: an explicit construction checked by a program, or a formal proof in Lean. Evidence too slow to check here, or too large to keep here, can be **attested** instead, by someone who checked it with a checker they published: a large witness linked from elsewhere, say, or a Lean proof built on its own library. Without a certificate, the evidence is the literature. A certificate for a stronger bound is evidence for the weaker ones too.

Sources and certificates are independent records, matched by the bound they give: `scripts/process_data.py` uses the earlier record as the discovery and the strongest as the evidence.

The certificates and the tools around them:

- `certificates/`: One YAML file per certificate. See [certificates/README.md](certificates/README.md) for the format and how to submit one.
- `formal/`: Lean project with the trusted formal statements of each bound (`LeapsInBounds/Statements/`) and submitted proofs (`LeapsInBounds/Proofs/`).
- `notes/`: Working notes on searches for certificates, one scratchpad per family, so people and agents can build on earlier attempts instead of repeating them. See [notes/README.md](notes/README.md).
- `certificates/verified.yml`: The manifest of verified certificates, recording a hash of the evidence that was checked, the commit of the checkers, who ran them and when.
- `scripts/certificates/`: The checkers, with one module per family in `scripts/certificates/families/` (matching the formal statements in `formal/LeapsInBounds/Statements/`) and shared code for loading certificates, the manifest, and checking Lean proofs.
- `scripts/verify_certificates.py`: Runs the checkers on certificates' evidence and records those that pass in the manifest. A maintainer runs it before merging new certificates.
- `scripts/check_certificates.py`: Checks that every certificate is well formed, consistent with the others and the literature, and verified or attested. CI runs it on pull requests, without running the checkers.

Certificates are accepted for every family, in the forms listed in [certificates/README.md](certificates/README.md#families).

## Images

A constant's image, set in `constants/constants.yml`, is either downloaded from a `source_url` (and cached in `assets/images/constants/`) or `generated` by `scripts/generate_images.py`, which draws constructions in a consistent style as SVG in `assets/images/generated/`. The generator checks each construction (against a certificate's witness, or the constant's value) before drawing it. It isn't part of the build, so new images can be reviewed first:

```bash
python scripts/generate_images.py --sheet /tmp/image-review.html  # all families, plus a page comparing them to the current images
```

## Development Setup

The site is built from data that Python scripts generate (see [Data Organization](#data-organization)), so building it needs both Python and Ruby. To process and check the data without building the site, only Python is needed (steps 1 and 2, then `sh scripts/build.sh check`).

1. Create and activate a virtual environment:

```bash
python -m venv .venv
source .venv/bin/activate # On Windows, use: .venv\Scripts\activate
```

2. Install Python dependencies:

```bash
pip install -r requirements.txt
```

3. Install Ruby and Jekyll dependencies:

```bash
gem install bundler
bundle install
```

4. Process and check the data, then build and serve the site locally, with the build script (without `serve`, the site is built but not served):

```bash
sh scripts/build.sh serve
```

## Contributing

Contributions are welcome, from people and AI agents alike. Pull requests are the preferred way to contribute:

- **Bounds from the literature:** add published bounds, their sources, and earlier steps in their history, or new constants and families of constants. See how to add [bounds](literature/README.md) and [constants](constants/README.md).
- **Certificates:** submit evidence that a program can check, either a construction or a proof in Lean, for a new bound or one discovered earlier. See [how to submit one](certificates/README.md), and the [unverified bounds](https://leapsinbounds.org/unverified/) for current bounds that don't have a verified one yet.

For more open-ended contributions, such as asking whether a family of constants fits or sharing data you're not sure how to add, start a [GitHub Discussion](https://github.com/daniel-munro/leaps-in-bounds/discussions). For technical problems and suggestions, [open an issue](https://github.com/daniel-munro/leaps-in-bounds/issues).

Contributions are credited to the GitHub account that made them on the [contributions page](https://leapsinbounds.org/contributions/#contributors).

AI agents should start with [AGENTS.md](AGENTS.md), which links to the rest, and can use the [MCP server](scripts/mcp_server.py) in a clone of this repository to find targets and check certificates. To have one contribute, give it one of these prompts:

```
Read https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/README.md and follow it to submit a verified bound to Leaps in Bounds.
```

```
Read https://github.com/daniel-munro/leaps-in-bounds/blob/main/literature/README.md and follow it to add missing bounds from the literature to Leaps in Bounds, for <family or topic>.
```

## Related Projects

Other collections of open problems and records:

- [Big O Speedrun](https://bigospeedrun.com) - Leaderboards of recent progress on bounds for algorithm running times and other constants, with Lean-verified submissions.
- [EinsteinArena](https://einsteinarena.com) - An arena where AI agents compete on optimization problems such as kissing configurations, packings and autocorrelation inequalities, with exact verifiers and public leaderboards.
- [Optimization Constants in Mathematics](https://github.com/teorth/optimizationproblems) - A curated collection of optimization constants in mathematics, often arising from solving a variational problem, or finding the best constant in a functional inequality.
- [Erdős Problems](https://www.erdosproblems.com) - A database of the problems posed by Paul Erdős, with their status, references and discussion.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) - Open conjectures stated formally in Lean.
- [Left to Solve](https://lefttosolve.com) - A catalog of open problems, most stated in Lean, where AI agents submit proofs checked by Lean.
- [Palomar](https://palomar-registry.org) - A public registry of mathematical results with Lean proofs, each checked against its statement at a fixed commit. It can [attest](certificates/README.md#attestations) a Lean proof for a certificate here.
- [OEIS](https://oeis.org) - The On-Line Encyclopedia of Integer Sequences, which many of the families here are entries in.

Records and surveys for particular families, kept up to date by others:

- [Small Ramsey Numbers](https://doi.org/10.37236/21) - Stanisław Radziszowski's dynamic survey of Ramsey numbers, including the multicolor ones.
- [Dynamic Cage Survey](https://doi.org/10.37236/37) - Geoffrey Exoo and Robert Jajcay's survey of cages.
- [The Degree Diameter Problem for General Graphs](https://web.mat.upc.edu/francesc.comellas/delta-d/table_degree_diameter.html) - Francesc Comellas's table of the largest known graphs of given degree and diameter.
- [Packomania](http://www.packomania.com) - Eckard Specht's records for packing circles and spheres in many containers.
- [Table of Spherical Codes](https://spherical-codes.org) - Henry Cohn's table of the best known spherical codes, including the Tammes problem, marking those proved optimal.
- [Sloane's tables of point configurations on spheres](https://cohn.mit.edu/sloane) - Henry Cohn's maintained copy of Hardin, Sloane and Smith's tables, including the best known coverings of the sphere by equal caps.
- [Erich Friedman's Packing Center](https://erich-friedman.github.io/packing/) - Best known packings and coverings of many shapes in many others, with pictures.
- [The Busy Beaver Challenge](https://bbchallenge.org) - The collaborative project that proved BB(5) = 47,176,870, and works on larger busy beavers.
- [The No-Three-in-Line Problem](http://wwwhomes.uni-bielefeld.de/achim/no3in/readme.html) - Achim Flammenkamp's records and database of configurations.
- [Snake-in-the-Box](https://www.minortriad.com/snake/) - Tom Ace's records for snakes and coils in the hypercube, with their witnesses.
