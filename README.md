# Clique transversals from order 71 in K₄-free graphs

Carlos Ibáñez Sánchez · Casibus Perplexis · 17 December 2026 · v4.0.0

**Partial result on [Erdős problem 151](https://www.erdosproblemaday.com/problem/151).** For every finite simple K₄-free graph on n ≥ 71 vertices, a set of at most n − min{H(n),14} vertices meets every inclusion-maximal clique of size at least two. H(n) is the smallest independence number of a triangle-free graph on n vertices. For n = 71, 72, 73 the resulting bound is n − H(n). This does not resolve the unrestricted problem or determine H at those orders.

Read the [research note](Erdos151.md), the [final Lean statements](Final71.lean) and [attribution and licenses](NOTICE.md). The article credits prior work, including the argument for 73. The threshold 71 in the edge-Ramsey branch and the lemma with five locally colourable marked edges are proposed for review. No absolute priority is claimed.

The proof has explicit premises R(3,6) ≤ 18, R(3,8) ≤ 28, R(3,10) ≤ 41 and, for the finite-order corollary, a known graph of order 73. The article explains each one. The independent graph check is external to Lean. The accompanying PDF is named `Casibus_Erdos_151_v4.pdf` and has SHA-256 `15560b106e2b49be516e4ce8ef2b865cd66db043d7576a507841cb828e729198`. The Markdown text and scripts are included in the companion source archive.

The project used OpenAI Codex for substantial mathematical, software and writing work and Gemini and Claude to critique proof sketches. This is a research submission. For bibliographic, licensing and review details see the research note and NOTICE.md.

## Read and reproduce the research note

[Article PDF](Casibus_Erdos_151_v4.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25332928) · [Source archive](Casibus_Erdos_151_Codigo_v4.zip) · [Full verification log](verificacion.txt)

The complete source archive contains 57 Lean modules, the supporting Python programs, a dependency-ordered verification script, documentation, logs and an internal checksum manifest. It is also deposited with the article. The three Lean files at repository root are identical browseable excerpts. Use the complete extracted directory to build the proofs.

1. Install Lean 4.37.0 and Python 3.9 or later. No Mathlib or external Python packages are needed.
2. Check SHA-256 using the manifest at this level. On Linux substitute `sha256sum` for `shasum -a 256`.
3. Extract the source archive, verify its own manifest and run the offline checks.

```sh
shasum -a 256 -c SHA256SUMS
unzip Casibus_Erdos_151_Codigo_v4.zip
cd Erdos151-v4
shasum -a 256 -c SHA256SUMS
lean --version
python3 -X utf8 verificar.py
```

This builds the Lean declarations from source with trust level zero and warnings treated as errors, rejects 17 modified proofs, and runs five auxiliary checks. The external graph is explicitly skipped in that invocation. To reproduce the separate finite witness check, download [the original graph6 file](https://www.ramseygraphs.org/graph/3-15-73-1/graph6.g6) attributed to M. Kolodyazhny (2016). Then run the following command from the extracted directory, giving the actual path to the downloaded file.

```sh
python3 -X utf8 verificar.py --graph6 /path/to/3-15-73-1.g6
```

The [transversal definition](Statement.lean), [selection premises](Stage71.lean) and [conclusions](Final71.lean) are also readable separately here. Read the README in the archive for the formal interface, optional graph check and full test scope.

## Citation

Carlos Ibáñez Sánchez (2026). *Clique transversals from order 71 in K₄-free graphs*. Casibus Perplexis, v4.0.0. [doi:10.5281/zenodo.25332928](https://doi.org/10.5281/zenodo.25332928).

Original code is available under Apache 2.0. Original text is available under CC BY 4.0. Attribution of external material is retained as described in [NOTICE.md](NOTICE.md).
