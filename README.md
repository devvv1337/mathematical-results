# Mathematical Results

## Conjectures

| Source | Result | Proof | Lean 4 | Published |
| --- | --- | --- | --- | --- |
| [OEIS A202674](https://oeis.org/A202674) · P. Bala | The row polynomials of the odd-number self-fusion matrix have all zeros on the unit circle. The only possible multiple zero is −1. | [PDF](oeis/A202674/proof.pdf) | — | 2026-12-12 |
| [K. Izzi, §4](https://doi.org/10.5281/zenodo.24646571) | Spiders of forks cannot maximize the signless Laplacian to degree-ratio Sombor quotient for n ≥ 1601. We determine the asymptotic maximum over all trees. | [PDF](zenodo/24646571/proof.pdf) | — | 2026-12-12 |
| [OEIS A398180](https://oeis.org/A398180) · M. Granvik | Five identities for the triangle, with the index shift corrected for the row sums. | [PDF](oeis/A398180/proof.pdf) | [Lean](oeis/A398180/Granvik.lean) | 2026-12-12 |
| [Ding, Zuo & Jahanbani, Conjectures 1 and 3](https://doi.org/10.46793/match.98-1.46726) | We determine the extremal triplet Sombor indices for unicyclic graphs and the unique minimizing trees at prescribed maximum degree. | [PDF](match/98-1-457/proof.pdf) | — | 2026-12-12 |
| [P. M. King, §6.3](https://doi.org/10.46793/match.98-1.24526) · [N. O. Gowda, §4](https://doi.org/10.5281/zenodo.24755761) | The cyclomatic lower bound fails. We give an exact distance formula and show that the maximum squared threshold distance of trees is $n^{3/2}/3+O(n)$. | [PDF](match/98-1-149/proof.pdf) | — | 2026-12-12 |
| [G.-C. Lau, Conjecture 3.3](https://arxiv.org/pdf/2612.16288v1#page=13) | Infinitely many tripartite graphs admit a three-weight local antimagic total labeling with the prescribed numbers of components and leaves and prescribed cycle rank. | [PDF](arxiv/2612.16288/conjecture-3.3/proof.pdf) | — | 2026-12-12 |
| [Contracter, Conjecture B](https://math.stackexchange.com/q/5158273) | A legal 26-move domino play contains a filled 5 × 5 square. The occupied set also includes cells outside that square. | [PDF](mathse/5158273/proof.pdf) | [Lean](mathse/5158273/Domino.lean) | 2026-12-12 |
| [Q. Din, Open Problem 1](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=25) | A four-hexagon zigzag beats the linear acene. The minimum resonance-weighted Kirchhoff index on the hexagonal lattice grows as Θ(h⁵ᐟ²). | [PDF](match/97-2-561/minimum/proof.pdf) | — | 2026-12-12 |
| [Silva, Nicodemos, Ponciano & Dantas, Conjecture 3](https://match.pmf.kg.ac.rs/electronic_versions/Match96/n2/match96n2_669-691.pdf#page=22) | The diameter formula fails for infinitely many icosahedral fullerenes. For parameters (4, 7) it predicts either 53 or 55, while the actual diameter is 52. | [PDF](match/96-2-669/proof.pdf) | — | 2026-12-12 |
| [G.-C. Lau, Conjecture 3.2](https://arxiv.org/pdf/2612.16288v1#page=13) | For equal leg length $a\ge 3$, spiders have local antimagic total chromatic number three whenever $k\ge 15\lceil a/2\rceil-5$. For even $a\ge 4$, the upper bound holds for every $k\ge 3$. | [PDF](arxiv/2612.16288/conjecture-3.2/proof.pdf) | — | 2026-12-12 |

## Related results

| Problem | Result | Proof | Lean 4 | Published |
| --- | --- | --- | --- | --- |
| [Erdős #708](https://www.erdosproblems.com/708) · General inputs | $g(n) \le 2n-\lfloor n^{1/32}\rfloor$ for all sufficiently large $n$, using [DenisUkranian, Lemma 5](https://github.com/DenisUkranian/erdos-708-research/tree/312cc19f871f36a9d379fa8df360a399ad61457c/research/integral_bound_2026_12_12). | [Preprint](erdos-708/power-saving/proof.pdf) | — | 2026-12-12 |
| [Erdős #708](https://www.erdosproblems.com/708) · Prime inputs | The worst-case ratio between the integral and capped fractional cover numbers is Θ(log n). | [PDF](erdos-708/prime-gap/proof.pdf) | — | 2026-12-12 |
| [Q. Din, §8(1)](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=26) | For all sufficiently large $h$, the unique maximizer of the resonance-weighted Kirchhoff index has three balanced straight arms. The maximum is $32h^5/243+O(h^4)$. | [PDF](match/97-2-561/maximum/proof.pdf) | — | 2026-12-12 |
| [Dang Dang, question added 3 November](https://math.stackexchange.com/revisions/5149777/4) | If $T$ is the index of the first repeat in independent draws from $p$, then $1/\sum_i p_i^2 \leq \mathbb{E}\binom{T}{2} \leq \exp H(p)$. Both equalities characterize uniformity on the support. | [PDF](mathse/5149777/proof.pdf) | — | 2026-12-12 |
| [K. Fathi](https://doi.org/10.5281/zenodo.23933091) · Marked minima | For a single poset, the least incomparability degree bound allowing $k$ marked minima with no balanced pair is $\Theta((3/2)^k)$. We give the exact exponential rate for $0<\alpha\le 3/8$. | [PDF](posets/marked-minima/proof.pdf) | — | 2026-12-12 |
| [1/3–2/3 conjecture](https://doi.org/10.5281/zenodo.25094715) · Height at most three | Every nonchain of height at most three has a balanced pair. The balance constant exceeds $42/125$ except in the three equality cases at $1/3$. Includes six integer certificates and uses [Gupta](https://arxiv.org/abs/2607.23926v2) through order 14. | [PDF](posets/height-three/proof.pdf) | — | 2026-12-12 |
| [Erdős #708](https://www.erdosproblems.com/708) · Eventual exact formula | For all sufficiently large $n$, $g(n)=2n+1-\left\lceil(\sqrt{24n+1}-1)/2\right\rceil$ for unrestricted inputs, with the at-most convention. The numerical threshold is unspecified. | [PDF](erdos-708/eventual-formula/proof.pdf) | — | 2026-12-12 |
