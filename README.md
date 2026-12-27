# The Sharp Slicing Conjecture for Symmetric Convex Bodies and Its Entropy Form Stand or Fall Together, Equality Cases Included

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/BFKVP.XRHML  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25677927  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25664165

## Abstract

We prove that Var(X^T M X) ≤ 5.49 tr M² for every isotropic log-concave random vector X in ℝ^n with an even law and every real symmetric n × n matrix M. Letwin proved this bound with the constant 8 for all isotropic log-concave laws, and 8 is attained there by products of centered exponential laws. For even laws the products of symmetric exponential laws show that the constant cannot be smaller than 5. We apply our bound to the slicing problem. Its sharp form for origin-symmetric convex bodies conjectures that the cube has the largest isotropic constant. Its entropy form conjectures that Φ(f) = n log 12 + log det Cov(f) − 2h(f) ≤ 0 for every even log-concave probability density f on ℝ^n, where h is the differential entropy. For every nonuniform f, a normalized power f^t or an explicit even log-concave density in one more dimension has a strictly larger value of Φ. This argument needs a variance constant below 6. We also prove that the geometric inequality in dimension n + 11 alone implies the entropy inequality in dimension n, strictly for nonuniform densities. We construct an origin-symmetric convex body B in ℝ^(n+11) for which Φ(U_B) − Φ(f) is at least an absolute positive constant times (h(f) + log ‖f‖_∞)/n + log(1 + Var(log f(X))), where X has density f and U_B is uniform on B. Consequently the two conjectures, each stated in all dimensions and together with its equality cases, are equivalent. We prove neither of them. For the variance bound we estimate the Stein kernel that is obtained from the optimal transport of the Gaussian measure and the Ornstein–Uhlenbeck resolvent. The main new step tests the transport identity both with the fourth power of the derivative of the transport map and with a mixed matrix polynomial.

## Contents

- `paper/even_log_concave_quadratic_variance_v2.pdf`: the paper (v2, 17 pages).
- `paper/even_log_concave_quadratic_variance_v2.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:05:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981716** (`2026-12-26 18:31:29 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 06:29:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981802** (`2026-12-27 06:59:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
