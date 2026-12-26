# Four vertices detect equality of additive orders

A proposed characterization for [Erdős and Graham, Remark 3(iii), p. 206](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6). The mathematical claims to check are the two theorems in [Challenge.lean](Challenge.lean). Their proofs are in [Solution.lean](Solution.lean). The four order definitions, the answer and every graph definition are fixed in the Challenge. [Comparator](comparator.json) leaves only the two theorem proofs open there.

[Short paper](https://github.com/Javilop/erdos-338-restricted-order/blob/fe3dc1ce0e5372a87f6b8a62bfc62475d0e70d96/papers/four-vertices.pdf) · [Proof of the criterion](Four.lean) · [Why three vertices fail](Three.lean) · [The exact orders](ExplicitBasis.lean) · [Provenance](formalization.yaml)

## The criterion

Work with a set $A$ of natural numbers. The ordinary order is the least $h$ such that every sufficiently large integer is a sum of at most $h$ terms from $A$, allowing repetitions. A basis is a set with such an $h$. The restricted order requires distinct terms and is infinite if no finite order works. Zero may belong to $A$.

Fix the ordinary order $h$. Make two sets of totals directly from elements of $A$.

- $C$ consists of totals admitting a representation by at most $h$ **positive** terms from $A$, with some term repeated. One such representation suffices.
- $V$ consists of totals admitting a representation by at most $h$ **distinct** terms from $A$. The empty sum gives the vertex zero.

Choose $m$ distinct totals from $C$ and keep only the set $P$ of sums of two different chosen totals. Put an edge between different vertices $u,v$ in $V$ when $u+v$ belongs to $P$. The six edges of a four-clique may use unrelated witnesses. Its four vertices need not be chosen totals.

**The first theorem** (`Erdos338.erdos_338.variants.eq_order`) says that a basis has equal orders if and only if some $m$ forces a four-clique for every such choice.

The test reads the first $m$ entries of a strictly increasing sequence. Every finite increasing list of natural numbers extends to such a sequence. If there are fewer than $m$ available totals, the universal test at $m$ holds vacuously. This includes order one, where $C$ is empty. For a fixed finite choice, any vertex used by an edge is bounded by the largest element of $P$. If $P$ is empty there are no edges. The theorem supplies no algorithm for finding $m$ for an arbitrary infinite basis.

### What the equivalence uses

[Four.forward](Four.lean) takes an eventual threshold $N$ for distinct representations with budget $h$. Of $N+4$ chosen totals at least four are at least $N$. They themselves give the clique.

For the converse, a failure at budget $h$ yields arbitrarily large missing totals with an ordinary representation. Dropping all zero terms leaves positive words, necessarily with repetitions. [BadFlower.lean](BadFlower.lean) supplies a sequence of such totals with $4x_i<x_j$ for $i<j$. All its entries lie outside $V$.

The key recovery step in [Four.recover](Four.lean) is independent of the basis. Suppose $a<b<c<d$ give a clique from these pair sums. Write $c+d=x_t+x_M$ with $t<M$. Every edge at $d$ uses $x_M$ as the larger input, by the gaps. Write the other two as $a+d=x_r+x_M$ and $b+d=x_s+x_M$. The indices $r,s,t$ are distinct. If $a+c=x_p+x_q$, the two identities

$$
(a+b)+x_t=(a+c)+x_s,\qquad
(b+c)+x_r=(a+c)+x_s
$$

force $r,t$ to be $p,q$ in some order. Indeed, equal three-term sums in the sparse sequence have the same indices with multiplicity, by cancelling common terms and comparing the largest term left on either side. The Lean proof uses just the needed membership implication. Thus $a+c=x_r+x_t$ and $d=x_M$. This contradicts $d\in V$. [Four.at_budget](Four.lean) gives the equivalence at a prescribed ordinary budget. Passing to the least such budget gives the first theorem.

## Sharpness

**The second theorem** (`Erdos338.fourCliqueSharp`) fixes the set $B$ of positive integers remaining after deleting $(s,2s]$ for $s=8,64,512,\ldots$. Its ordinary order is two and its restricted order is three. Each $2s$ fails at budget two with distinct terms. Nevertheless **every six distinct positive inputs** give a triangle at budget two, even without requiring the inputs to belong to $C$. The theorem also states that the triangle analogue passes and the four-clique condition fails.

Here are the two ingredients in [Three.lean](Three.lean) and [ExplicitBasis.lean](ExplicitBasis.lean).

1. A deleted number $n$ strictly between $s$ and $2s$ splits as $\lfloor(n-1)/2\rfloor$ and its complement in $n$. Both terms survive and are different. The endpoint $2s$ needs the repeated pair $s+s$ at budget two, but $s+(s-1)+1$ works at budget three with distinct terms. The infinitely many deletions and endpoints give the lower bounds.
2. If at least three of the six inputs lie in $V$, those three give the triangle. Otherwise at least four are endpoints $2a<2b<2c<2d$. Take $d+a+b-c$, $d+a+c-b$, $d+b+c-a$. They are strictly increasing in the interval $(d/2,3d/2)$, which misses all endpoints. Their pair sums are the sums of $2d$ with $2a,2b,2c$.

In particular, choosing a smaller positive clique size cannot characterize equality for all bases in this test.

## Scope and prior work

[Erdős and Graham](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6) ask for necessary and sufficient conditions. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/1076d77b36b87e3b467fa87052a97951773191e9/FormalConjectures/ErdosProblems/338.lean#L105-L118) leaves the condition open. The first theorem fixes one explicit answer. Whether the test is a useful historical characterization is a separate mathematical judgment. In elementary terms, equality at the ordinary order is also equivalent to finiteness of $C\setminus V$. The four-clique theorem detects this through the support of pair sums. The sharpness example quantifies what changes when the pattern is weakened. No claim is made that the test simplifies all classical examples.

[Chen, Yang and Zhao](https://arxiv.org/abs/2611.33191v2) treat existence of finite restricted order. [Rahim Iqbal](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000029&version=1) formalized the first two parts and established an exact order-two criterion and topological obstructions for part (iii). [Leo Gao’s completion-core criterion](https://github.com/Leo66Gao/solved-conjectures/tree/654a6cd3a1ce8e6059fe299bef135239c1c1d6dd/erdos-338/part-iii) already treats arbitrary finite orders by checking ordinary completions separately at every sufficiently large target. The contribution here is a graph on distinct totals driven by a single set of pair sums for each selection, with a sharp pattern size independent of the order. The proof uses no result of Gao. Its proof uses Iqbal's definitions, without requiring the earlier existence theorem, uniform bound or descriptive-set-theoretic results. This project also gave a longer [sunflower condition](Decision.lean) for equality. The graph proof uses an extraction lemma from that development and does not assume the sunflower equivalence.

The two compared theorems are unconditional. They depend on `propext`, `Classical.choice` and `Quot.sound`. A three-square hypothesis used in a separate triangular-number example, the difference-hierarchy analysis and the manuscript's quadratic example play no role in either proof. See [formalization.yaml](formalization.yaml) for source relationships and limits.

## Check the result

Use Lean 4.36.0 and the committed Lake manifest. The ordinary build targets are the Challenge and Solution.

```sh
lake exe cache get
lake build Challenge Solution
```

Two warnings in the Challenge are intentional theorem placeholders. The Solution has no placeholders. It imports the proof of the graph characterization and the sharpness example through 16 modules including itself. The Challenge imports only Mathlib modules. Do not import Challenge and Solution together. They provide alternative declarations with the same names.

For an independent comparison on a Linux host supporting the Lean sandbox and `bubblewrap`, run

```sh
lake comparator --config comparator.json
```

The manual [mechanical preflight](.github/workflows/palomar-preflight.yml) calls the public Palomar workflow at a pinned revision. A preflight is advisory. Registration requires a separate application and review.

### Check the full port

```sh
python3 verify.py --sources
lake build Audit
lake env python3 verify.py
```

The first command inverts the header edits and checks digests against [the original sources](provenance/port.json). The last command requires Python 3.10 or later. It compiles into an empty temporary directory using Lake's dependency paths, checks the 627 ordered axiom reports, rejects two corrupted reports, and repeats all 307 altered statements outside the local negative-test tactic. It checks the two additional axiom reports and three definitional identities for the Solution. It then asks `leanchecker --fresh` to replay Audit and Solution separately with their imports.

Audit reproduces the 133-module scope of [the original graph development](https://github.com/Javilop/erdos-338-restricted-order/tree/f5c7e87e000cfc99524b47696b660060d33a0c69). It includes [Decision.lean](Decision.lean), whose equality answer is the earlier sunflower characterization. It never imports Solution. The two declarations to compare are exclusively those in [comparator.json](comparator.json). These are separate from the broader audit.

## Authorship and reuse

Javi Lopez coordinated the project. OpenAI Codex (Astra) developed the four-vertex argument and the sharpness example, wrote their Lean proofs and prepared this port. Claude contributed adversarial readings and independent tests. The name *Er Magnific* acknowledges Magnific's support for computation. The development is distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution and a record of changes.
