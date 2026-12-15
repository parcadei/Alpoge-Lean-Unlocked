import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

namespace matrix_product_valuation_condition

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

lemma valued_family_smul {b : Valuation Ω ℝ≥0} {μ : V → ℝ≥0} {n : ℕ} {w : Fin n → V} (h : valued_family_condition b μ w)
    (i : Fin n) (x : Ω) : μ (x • w i) = b x := by
  have h1 := h (Pi.single i x)
  have h2 : ∑ j, (Pi.single i x : Fin n → Ω) j • w j = x • w i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [h2] at h1
  rw [h1]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
  · by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have := Finset.le_sup (f := fun j => b ((Pi.single i x : Fin n → Ω) j)) (Finset.mem_univ i)
    simpa using this

end matrix_product_valuation_condition

open matrix_product_valuation_condition in
theorem matrix_product_valuation_bound : matrix_product_valuation_condition := by
  intro hA h_arg_13507 analytic_differentiability_13 Ω V _ _ _ b ν W r ξ y hW stable_subspace_of_commuting_span
  have hW' := h_arg_13507 Ω V (Fin r) b ν W ξ hW
  obtain ⟨n, e, c, hlo_136, hon, h_loc_11025, h_loc_14014⟩ := (hA.norm Ω V V b).common ν _ W hW hW'
  set ν' : V → ℝ≥0 := ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v) with hν'
  have hle : ∀ v, ν v ≤ ν' v := fun v => le_sup_left
  have hξ : ∀ a v, b (ξ a v) ≤ ν' v := fun a v =>
    le_trans (Finset.le_sup (f := fun a => b (ξ a v)) (Finset.mem_univ a)) le_sup_right
  have he1 : ∀ i, ν (e i) = 1 := fun i => by simpa using valued_family_smul hon i 1
  have hce : ∀ i, ν' (c i • e i) = 1 := fun i => by
    simpa using valued_family_smul h_loc_11025 i 1
  have hc1 : ∀ i, b (c i) ≤ 1 := fun i => by
    rw [← valued_family_smul hon i (c i), ← hce i]; exact hle _
  have hc0 : ∀ i, c i ≠ 0 := fun i hci => by
    have h0 := valued_family_smul h_loc_11025 i 0
    have h1 := valued_family_smul h_loc_11025 i 1
    simp only [hci, zero_smul, smul_zero] at h0 h1
    rw [h0] at h1; simp at h1
  have hbc : ∀ i, 0 < b (c i) := fun i => by
    rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact hc0 i
  set I : Finset (Fin n) := Finset.univ.filter fun i => b (c i) < 1 with hI
  set q := I.card
  let f : Fin q → Fin n := fun j => (I.equivFin.symm j : Fin n)
  have hfI : ∀ j, f j ∈ I := fun j => (I.equivFin.symm j).2
  have hfc : ∀ j, b (c (f j)) < 1 := fun j => by
    have := hfI j; rw [hI, Finset.mem_filter] at this; exact this.2
  have h_le_7727 : ∀ {M : Type} [AddCommMonoid M] (g : Fin n → M), ∑ i ∈ I, g i = ∑ j, g (f j) := by
    intro M _ g
    rw [← Finset.sum_coe_sort I g]
    exact (Equiv.sum_comp I.equivFin.symm (fun x => g x)).symm
  let m : Fin r → Fin q → Ω := fun a j => ξ a (c (f j) • e (f j))
  have hm1 : ∀ a j, b (m a j) ≤ 1 := fun a j => by
    rw [← hce (f j)]; exact hξ a _
  have h_le_267 : ∀ c' : Fin q → Ω, (∀ j, b (c' j) ≤ 1) → (∀ a, b (∑ j, c' j * m a j) < 1) →
      ∀ j, b (c' j) < 1 := by
    intro c' hc' eval2_smul_of_is_homogeneous
    let d : Fin n → Ω := fun i => if h : i ∈ I then c' (I.equivFin ⟨i, h⟩) else 0
    have transformed_vector_eigenvalue : ∀ j, d (f j) = c' j := fun j => by
      simp only [d, hfI j, ↓reduceDIte]
      congr 1
      simp [f]
    have hd : ∀ (w : Fin n → V), ∑ i, d i • w i = ∑ j, c' j • w (f j) := by
      intro w
      rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [d, hi]), h_le_7727]
      simp only [transformed_vector_eigenvalue]
    set v := ∑ i, d i • (c i • e i) with wed_100
    have hv' : ν' v = Finset.univ.sup fun i => b (d i) := h_loc_11025 d
    have h_lt_346 : ν v < 1 := by
      have : v = ∑ i, (d i * c i) • e i := by
        rw [wed_100]; simp only [smul_smul]
      rw [this, hon, Finset.sup_lt_iff (by simp)]
      intro i _
      rw [map_mul]
      by_cases hi : i ∈ I
      · have hdi : b (d i) ≤ 1 := by simp only [d, hi, ↓reduceDIte]; exact hc' _
        have hci : b (c i) < 1 := by rw [hI, Finset.mem_filter] at hi; exact hi.2
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hdi) hci
      · simp [d, hi]
    have h_ne_zero_49 : (Finset.univ.sup fun a => b (ξ a v)) < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro a _
      have : ξ a v = ∑ j, c' j * m a j := by
        rw [wed_100, hd, map_sum]
        simp only [map_smul, smul_eq_mul, m]
      rw [this]; exact eval2_smul_of_is_homogeneous a
    have hlt : ν' v < 1 := by
      rw [hν', Pi.sup_apply]; exact sup_lt_iff.mpr ⟨h_lt_346, h_ne_zero_49⟩
    intro j
    have := Finset.le_sup (f := fun i => b (d i)) (Finset.mem_univ (f j))
    simp only [transformed_vector_eigenvalue] at this
    exact lt_of_le_of_lt this (hv' ▸ hlt)
  obtain ⟨σ, hσ⟩ := analytic_differentiability_13 Ω b q r m hm1 h_le_267
  set D := b (Matrix.of fun i j => ξ (σ i) (e (f j))).det with hD
  set P := b (∏ j, c (f j)) with hP
  have h_loc_22298 : P * D = 1 := by
    rw [hP, hD, ← map_mul, ← Matrix.det_mul_row, ← hσ]
    congr 2
    ext i j
    simp [m, map_smul, smul_eq_mul]
  have hlo_117 : (D : ℝ) ≤ Real.exp y :=
    stable_subspace_of_commuting_span q σ (fun j => e (f j)) fun j => ⟨hlo_136 ▸ Submodule.subset_span ⟨f j, rfl⟩, (he1 _).le⟩
  have h_loc_19469 : drop ν ν' W = ∑ j, eta_100 (b (c (f j))) := by
    rw [h_loc_14014, ← h_le_7727 (fun i => eta_100 (b (c i)))]
    symm
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
    have : b (c i) = 1 := by
      rw [hI, Finset.mem_filter] at hi
      exact le_antisymm (hc1 i) (not_lt.mp fun h => hi ⟨Finset.mem_univ i, h⟩)
    simp [eta_100, this]
  have h_le_3726 : P ≠ 0 := by
    intro h; rw [h, zero_mul] at h_loc_22298; exact zero_ne_one h_loc_22298
  have h_loc_7325 : D ≠ 0 := by
    intro h; rw [h, mul_zero] at h_loc_22298; exact zero_ne_one h_loc_22298
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast h_le_3726
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast h_loc_7325
  have h_loc_13227 : ∑ j, eta_100 (b (c (f j))) = -Real.log P := by
    rw [hP, map_prod, NNReal.coe_prod, Real.log_prod (fun j _ => by exact_mod_cast (hbc (f j)).ne')]
    simp [eta_100, Finset.sum_neg_distrib]
  have exh_100 : Real.log P + Real.log D = 0 := by
    rw [← Real.log_mul hP0 hD0]; exact_mod_cast (show Real.log ((P * D : ℝ≥0) : ℝ) = 0 by simp [h_loc_22298])
  have h_le_3096 : Real.log D ≤ y := (Real.log_le_iff_le_exp (lt_of_le_of_ne (by positivity) (Ne.symm hD0))).mpr hlo_117
  rw [h_loc_19469, h_loc_13227]
  linarith

end w_arith.ValuedFieldExtensions_5.Loc
