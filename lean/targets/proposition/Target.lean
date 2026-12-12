import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let independencePolynomial := fun (U : Type) [Fintype U] [DecidableEq U]
        (edges : Finset (Finset U)) =>
      ∑ S ∈ (Finset.univ : Finset (Finset U)).filter (fun S => ∀ e ∈ edges, ¬ e ⊆ S),
        (Polynomial.X : Polynomial ℤ) ^ S.card
    ∀ (k : ℕ), 3 ≤ k →
      ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
        (edgesH : Finset (Finset V)) (edgesK : Finset (Finset W)),
        (∀ e ∈ edgesH, e.card = k) →
        (∀ e ∈ edgesK, e.card = k) →
        (∃ (n : ℕ) (order : Fin n ≃ V) (firstDominating : Bool), 0 < n ∧
          ∀ e : Finset (Fin n), e.card = k →
            (e.map order.toEmbedding ∈ edgesH ↔
              ∃ last ∈ e, (∀ i ∈ e, i ≤ last) ∧ k - 1 ≤ last.val ∧
                (last.val - (k - 1)) % 2 = (if firstDominating then 0 else 1))) →
        (∃ (c : W → ℝ) (τ : ℝ), ∀ S : Finset W, S.card = k →
          (S ∈ edgesK ↔ τ < ∑ v ∈ S, c v)) →
        independencePolynomial V edgesH = independencePolynomial W edgesK →
        ∃ σ : V ≃ W, ∀ e : Finset V, e ∈ edgesH ↔ e.map σ.toEmbedding ∈ edgesK
