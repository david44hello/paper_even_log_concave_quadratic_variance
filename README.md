# The Sharp Slicing Conjecture for Symmetric Convex Bodies and Its Entropy Form Stand or Fall Together, Equality Cases Included

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/BFKVP.XRHML  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25664166  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25664165

## Abstract

We prove that $\operatorname{Var}(X^{\mathsf T}MX)\le 5.49\,\operatorname{tr}M^2$ for every isotropic log-concave random vector $X$ in $\mathbb R^n$ with an even law and every real symmetric $n\times n$ matrix $M$. Letwin proved this bound with the constant $8$ for all isotropic log-concave laws, and $8$ is attained there by products of centered exponential laws. For even laws the products of symmetric exponential laws show that the constant cannot be smaller than $5$. We apply our bound to the slicing problem. Its sharp form for origin-symmetric convex bodies conjectures that the cube has the largest isotropic constant. Its entropy form conjectures that $\Phi(f)=n\log12+\log\det\operatorname{Cov}(f)-2h(f)\le0$ for every even log-concave probability density $f$ on $\mathbb R^n$, where $h$ is the differential entropy. We show that no $f$ that is not uniform on a convex body maximizes $\Phi$ over all dimensions: a normalized power $f^t$ or an explicit even log-concave density in one more dimension has a strictly larger value. In every sufficiently large dimension, depending on $f$, the uniform density on some origin-symmetric convex body also has a strictly larger value than $f$. The argument needs a variance constant below $6$, and the constant $8$ does not suffice for it. Consequently the two conjectures, each stated in all dimensions and together with its equality cases, are equivalent. We prove neither of them. For the variance bound we estimate the Stein kernel that is obtained from the optimal transport of the Gaussian measure and the Ornstein-Uhlenbeck resolvent. The main new step tests the transport identity both with the fourth power of the derivative of the transport map and with a mixed matrix polynomial.

## Contents

- `paper/even_log_concave_quadratic_variance_v1.pdf`: the paper (v1, 8 pages).
- `paper/even_log_concave_quadratic_variance_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:05:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981716** (`2026-12-26 18:31:29 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
