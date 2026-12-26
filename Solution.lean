/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Adapted for this comparison from FormalConjectures/ErdosProblems/338.lean,
google-deepmind/formal-conjectures at 1076d77b36b87e3b467fa87052a97951773191e9
and Javilop/formal-conjectures at 1ee2cce4629e2c6152d62e4788f38af396ea4539.
The four order definitions also appear in Rahim Iqbal's Erdos338/Defs.lean
at 07b506a8eb99095f154b56002b11b180aa406512. See NOTICE for the changes.
-/
module

public import ExplicitBasis

/-!
The four ordinary and restricted order definitions are public through
Erdos338.Defs. The proof uses the graph theorem and its explicit sharpness
example, independently of the earlier answer in Decision.lean.
-/

@[expose] public section
set_option autoImplicit false

namespace Erdos338
open Filter

/-- `n` is a sum of at most $h$ distinct elements of $A$. -/
def IsDistinctSum (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ ∑ x ∈ S, x = n

/-- `n` is a sum of at most $h$ positive elements of $A$ in which some element is repeated. -/
def IsRepeatedSum (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ R : Multiset ℕ, (∀ a ∈ R, a ∈ A ∧ 0 < a) ∧ R.card ≤ h ∧ ¬ R.Nodup ∧ R.sum = n

/-- For distinct $u,v$, the edge test is witnessed by $x_0, \dots, x_{m-1}$ if their sum is $x_i + x_j$ for some
$i < j < m$. -/
def PairSumJoined (x : ℕ → ℕ) (m u v : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = u + v

/-- There are four values $a < b < c < d$, each a sum of at most $h$ distinct elements of $A$, that
are pairwise joined by $x_0, \dots, x_{m-1}$. -/
def HasJoinedFour (A : Set ℕ) (h : ℕ) (x : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
    IsDistinctSum A h a ∧ IsDistinctSum A h b ∧ IsDistinctSum A h c ∧ IsDistinctSum A h d ∧
    PairSumJoined x m a b ∧ PairSumJoined x m a c ∧ PairSumJoined x m b c ∧
    PairSumJoined x m a d ∧ PairSumJoined x m b d ∧ PairSumJoined x m c d

/-- Some $m$ has the following property. For every increasing sequence $x$ whose first $m$ terms
are sums of at most $h$ positive elements of $A$ with a repeated element, four values are pairwise
joined by $x_0, \dots, x_{m-1}$. The terms of $x$ from index $m$ on play no role. -/
def FourCliqueTest (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, IsRepeatedSum A h (x i)) → HasJoinedFour A h x m

/-- The ordinary order is finite and the four-clique test holds at that least order. -/
def erdos_338.variants.eq_order.answer (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ FourCliqueTest A h

/-- A basis has equal ordinary and restricted orders if and only if a fixed
number of distinct repeated totals always forces a four-clique at its ordinary order. -/
theorem erdos_338.variants.eq_order :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ erdos_338.variants.eq_order.answer A) := by
  exact Erdos338.Four.eq_order

/-- Delete each interval $(8^{j+1}, 2 \cdot 8^{j+1}]$ from the positive integers. -/
def SharpBasis338 : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ j : ℕ, n ≤ 8^(j+1) ∨ 2*8^(j+1) < n}

/-- Three distinct vertices, pairwise joined using the same edge test as for four. -/
def HasJoinedThree (A : Set ℕ) (h : ℕ) (x : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧
    IsDistinctSum A h a ∧ IsDistinctSum A h b ∧ IsDistinctSum A h c ∧
    PairSumJoined x m a b ∧ PairSumJoined x m a c ∧ PairSumJoined x m b c

/-- This basis has orders two and three. Every six distinct positive inputs give a
triangle, even without the repetition hypothesis. The triangle analogue therefore
holds, whereas the four-clique test fails. Each deleted right endpoint witnesses
failure of distinct representation at budget two. -/
theorem fourCliqueSharp :
    basisOrder SharpBasis338 = 2 ∧ restrictedOrder SharpBasis338 = 3 ∧
    (∀ i : ℕ, ¬ IsDistinctSum SharpBasis338 2 (2*8^(i+1))) ∧
    (∀ x : ℕ → ℕ, StrictMono x → (∀ i < 6, 0 < x i) → HasJoinedThree SharpBasis338 2 x 6) ∧
    (∃ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
      (∀ i < m, IsRepeatedSum SharpBasis338 2 (x i)) → HasJoinedThree SharpBasis338 2 x m) ∧
    ¬ FourCliqueTest SharpBasis338 2 := by
  exact Erdos338.Four.Sharp.explicit_counterexample.2

end Erdos338
