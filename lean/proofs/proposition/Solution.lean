import Target

private def ZhangWitness.H : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun e => e.card = 3 ∧ (e = {0, 1, 2} ∨ 4 ∈ e)

private def ZhangWitness.weight (v : Fin 5) : ℕ := if v.val < 2 then 0 else 1

private def ZhangWitness.K : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun e => e.card = 3 ∧ 1 < ∑ v ∈ e, ZhangWitness.weight v

private theorem ZhangWitness.H_uniform : ∀ e ∈ ZhangWitness.H, e.card = 3 := by decide
private theorem ZhangWitness.K_uniform : ∀ e ∈ ZhangWitness.K, e.card = 3 := by decide

private theorem ZhangWitness.alternates :
    ∀ e : Finset (Fin 5), e.card = 3 →
      (e ∈ ZhangWitness.H ↔ ∃ last ∈ e, (∀ i ∈ e, i ≤ last) ∧
        2 ≤ last.val ∧ (last.val - 2) % 2 = 0) := by decide

private theorem ZhangWitness.independence_polynomials :
    (∑ S ∈ Finset.univ.filter (fun S => ∀ e ∈ ZhangWitness.H, ¬ e ⊆ S),
      (Polynomial.X : Polynomial ℤ) ^ S.card) =
    (∑ S ∈ Finset.univ.filter (fun S => ∀ e ∈ ZhangWitness.K, ¬ e ⊆ S),
      (Polynomial.X : Polynomial ℤ) ^ S.card) := by
  ext i
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have hsmall : ∀ j : Fin 6,
      (∑ S ∈ Finset.univ.filter (fun S => ∀ e ∈ ZhangWitness.H, ¬ e ⊆ S),
        (if j.val = S.card then 1 else 0 : ℤ)) =
      (∑ S ∈ Finset.univ.filter (fun S => ∀ e ∈ ZhangWitness.K, ¬ e ⊆ S),
        (if j.val = S.card then 1 else 0 : ℤ)) := by decide
  by_cases hi : i < 6
  · exact hsmall ⟨i, hi⟩
  · have hcard (S : Finset (Fin 5)) : i ≠ S.card := by
      have hs := Finset.card_le_univ S
      simp only [Fintype.card_fin] at hs
      omega
    simp [hcard]

private theorem ZhangWitness.H_dominates :
    ∀ e : Finset (Fin 5), e.card = 3 → 4 ∈ e → e ∈ ZhangWitness.H := by decide

private theorem ZhangWitness.K_avoids :
    ∀ v : Fin 5, ∃ e : Finset (Fin 5),
      e.card = 3 ∧ v ∈ e ∧ e ∉ ZhangWitness.K := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have hH := ZhangWitness.H_uniform
  have hK := ZhangWitness.K_uniform
  have horder :
      ∃ (n : ℕ) (order : Fin n ≃ Fin 5) (firstDominating : Bool), 0 < n ∧
        ∀ e : Finset (Fin n), e.card = 3 →
          (e.map order.toEmbedding ∈ ZhangWitness.H ↔
            ∃ last ∈ e, (∀ i ∈ e, i ≤ last) ∧ 3 - 1 ≤ last.val ∧
              (last.val - (3 - 1)) % 2 = (if firstDominating then 0 else 1)) := by
    refine ⟨5, Equiv.refl _, true, by decide, ?_⟩
    simpa using ZhangWitness.alternates
  have hthreshold :
      ∃ (c : Fin 5 → ℝ) (τ : ℝ), ∀ S : Finset (Fin 5), S.card = 3 →
        (S ∈ ZhangWitness.K ↔ τ < ∑ v ∈ S, c v) := by
    refine ⟨fun v => ZhangWitness.weight v, 1, fun S hS => ?_⟩
    simp only [ZhangWitness.K, Finset.mem_filter, Finset.mem_univ, true_and, hS]
    exact_mod_cast Iff.rfl
  obtain ⟨σ, hσ⟩ :=
    h 3 (by decide) (Fin 5) (Fin 5) ZhangWitness.H ZhangWitness.K hH hK horder hthreshold
      ZhangWitness.independence_polynomials
  obtain ⟨e, he, hve, hnK⟩ := ZhangWitness.K_avoids (σ 4)
  let preimage := e.map σ.symm.toEmbedding
  have hmap : preimage.map σ.toEmbedding = e := by
    have hcompose : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl _ := by
      apply Function.Embedding.ext
      intro v
      change σ (σ.symm v) = v
      exact σ.apply_symm_apply v
    dsimp only [preimage]
    rw [Finset.map_map, hcompose, Finset.map_refl]
  have hv : 4 ∈ preimage := Finset.mem_map.mpr ⟨σ 4, hve, σ.symm_apply_apply 4⟩
  have heH := ZhangWitness.H_dominates preimage (by simpa [preimage] using he) hv
  exact hnK (hmap ▸ (hσ preimage).mp heH)
