import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-- At every positive color count, all inclusion-maximal induced colorable
vertex sets have the order specified by the sequence. -/
def WellHuedCorona.HasSequence {V : Type} (G : SimpleGraph V) (a : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ S : Set V,
    Maximal (fun T : Set V => (G.induce T).Colorable k) S → S.ncard = a k

/-- The left copy is the complete graph K_n. The right copy has one leaf
per vertex, adjacent only to the left vertex with the same index. -/
def WellHuedCorona.completeCorona (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => j = i
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro x y
    rcases x with i | i <;> rcases y with j | j
    · exact Ne.symm
    all_goals exact id
  loopless := by
    constructor
    rintro (i | i) <;> simp

/-- Goddard, Kuenzel and Melville's Conjecture 1 with the known converse. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n : ℕ), 4 ≤ n →
    ((G.Connected ∧
        ∃ a : ℕ → ℕ, WellHuedCorona.HasSequence G a ∧ a 1 = n ∧ a 2 = a 1 + 2) ↔
      Nonempty (G ≃g WellHuedCorona.completeCorona n))
