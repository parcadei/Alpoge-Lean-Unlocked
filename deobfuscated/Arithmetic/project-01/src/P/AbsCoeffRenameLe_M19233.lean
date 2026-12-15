module
public import P.SeparatingIntegralElement_M44104

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

theorem abs_coeff_rename_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {s : ℕ} (h : ∀ a, |p.coeff a| ≤ s) (a : τ →₀ ℕ) :
    |(rename f p).coeff a| ≤ s := by
  classical
  by_cases ha : a ∈ (rename f p).support
  · rw [support_rename_of_injective hf] at ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    rw [coeff_rename_mapDomain f hf]
    exact h b
  · rw [mem_support_iff, not_not] at ha
    rw [ha]
    simp

namespace JacobianSystem

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem mem_map_dependent_iff (V : JacobianSystem α) (e : α ≃ β) (b : β) :
    b ∈ V.dependent.map e.toEmbedding ↔ e.symm b ∈ V.dependent :=
  Finset.mem_map_equiv

def dependent_reindex_equiv (V : JacobianSystem α) (e : α ≃ β) :
    V.dependent.map e.toEmbedding ≃ V.dependent where
  toFun i := ⟨e.symm i, (V.mem_map_dependent_iff e i).1 i.2⟩
  invFun j := ⟨e j, (V.mem_map_dependent_iff e _).2 (by simp)⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

def reindex_jacobian_system (V : JacobianSystem α) (e : α ≃ β) : JacobianSystem β where
  dependent := V.dependent.map e.toEmbedding
  eqn i := rename e (V.eqn (V.dependent_reindex_equiv e i))
  Δ := rename e V.Δ
  mul_right_compatibility := by
    have hM : (Matrix.of fun i j : V.dependent.map e.toEmbedding =>
        pderiv (j : β) (rename e (V.eqn (V.dependent_reindex_equiv e i)))) =
        (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).mapMatrix
          ((Matrix.of fun i j : V.dependent => pderiv (j : α) (V.eqn i)).submatrix
            (V.dependent_reindex_equiv e) (V.dependent_reindex_equiv e)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      conv_lhs => rw [← e.apply_symm_apply (j : β)]
      exact pderiv_rename (R := ℤ) e.injective _ _
    rw [hM, ← AlgHom.map_det, Matrix.det_submatrix_equiv_self]
    exact map_dvd _ V.mul_right_compatibility

theorem reindex_equation_eq_rename (V : JacobianSystem α) (e : α ≃ β) (x : V.dependent) :
    (V.reindex_jacobian_system e).eqn ⟨e x, (V.mem_map_dependent_iff e _).2 (by simp)⟩ =
      rename e (V.eqn x) := by
  change (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ) (V.eqn (V.dependent_reindex_equiv e _)) = _
  congr 2
  ext
  simp [dependent_reindex_equiv]

theorem rename_mem_span_equations (V : JacobianSystem α) (e : α ≃ β) {q : MvPolynomial α ℤ}
    (hq : q ∈ Ideal.span (Set.range V.eqn)) :
    rename e q ∈ Ideal.span (Set.range (V.reindex_jacobian_system e).eqn) := by
  have h := Ideal.mem_map_of_mem (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).toRingHom hq
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, V.reindex_equation_eq_rename e x⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem exists_preimage_of_mem_rename_vars (e : α ≃ β) {p : MvPolynomial α ℤ} {v : β}
    (wed_100 : v ∈ (rename e p).vars) : ∃ u ∈ p.vars, e u = v := by
  classical
  simpa using vars_rename (⇑e) p wed_100

theorem separating_integral_element_reindex (V : JacobianSystem α) (e : α ≃ β) (hV : V.SeparatingIntegralElement) :
    (V.reindex_jacobian_system e).SeparatingIntegralElement := by
  obtain ⟨d⟩ := hV
  have h_linIndep_45 : ∀ u, e u ∈ (V.reindex_jacobian_system e).dependent ↔ u ∈ V.dependent := fun u => by
    change e u ∈ V.dependent.map e.toEmbedding ↔ _
    simp
  have hlo_166 := V.reindex_equation_eq_rename e ⟨d.tower_1, d.mem_of_tower_constants⟩
  refine ⟨{
    tower_1 := e d.tower_1
    mem_of_tower_constants := (h_linIndep_45 _).2 d.mem_of_tower_constants
    degree := d.degree
    degree_pos := d.degree_pos
    leading := rename e d.leading
    remainder := rename e d.remainder
    polynomial_identity_2 := by
      rw [hlo_166, d.polynomial_identity_2]
      simp
    coefficient_identity_2 := by
      rw [degreeOf_rename_of_injective e.injective]
      exact d.coefficient_identity_2
    evaluation_identity := by
      intro v wed_100
      rw [hlo_166] at wed_100
      obtain ⟨u, hu, rfl⟩ := exists_preimage_of_mem_rename_vars e wed_100
      rcases d.evaluation_identity u hu with h | h
      · exact Or.inl (by rwa [h_linIndep_45])
      · exact Or.inr (by rw [h])
    polynomial_identity := by
      intro v wed_100
      obtain ⟨u, hu, rfl⟩ := exists_preimage_of_mem_rename_vars e wed_100
      rw [h_linIndep_45]
      exact d.polynomial_identity u hu
    denominator := rename e d.denominator
    coefficient_identity := by
      intro v wed_100
      obtain ⟨u, hu, rfl⟩ := exists_preimage_of_mem_rename_vars e wed_100
      rw [h_linIndep_45]
      exact d.coefficient_identity u hu
    exists_cleared_numerator := fun x => rename e (d.exists_cleared_numerator (e.symm x))
    substitution_identity_1 := by
      intro x hx eva_108 v wed_100
      obtain ⟨u, hu, rfl⟩ := exists_preimage_of_mem_rename_vars e wed_100
      have hx' : e.symm x ∈ V.dependent := by rwa [← h_linIndep_45, e.apply_symm_apply]
      have hne' : e.symm x ≠ d.tower_1 := fun h => eva_108 (by rw [← h, e.apply_symm_apply])
      rcases d.substitution_identity_1 _ hx' hne' u hu with h | h
      · exact Or.inl (by rwa [h_linIndep_45])
      · exact Or.inr (by rw [h])
    polynomial_identity_7 := by
      intro x eva_108
      have hne' : ((V.dependent_reindex_equiv e x : V.dependent) : α) ≠ d.tower_1 := fun h =>
        eva_108 (by rw [← h]; simp [dependent_reindex_equiv])
      change rename e (V.eqn (V.dependent_reindex_equiv e x)) = _
      rw [d.polynomial_identity_7 _ hne']
      simp [dependent_reindex_equiv]
    discriminant := rename e d.discriminant
    polynomial_map_condition := by
      intro v wed_100
      obtain ⟨u, hu, rfl⟩ := exists_preimage_of_mem_rename_vars e wed_100
      rw [h_linIndep_45]
      exact d.polynomial_map_condition u hu
    integer_coefficient_1 := rename e d.integer_coefficient_1
    integer_coefficient_2 := rename e d.integer_coefficient_2
    exists_integer_of_power_basis_exists_root := by
      rw [hlo_166, pderiv_rename e.injective, ← map_mul, ← map_mul, ← map_add, d.exists_integer_of_power_basis_exists_root]
    map_dvd_left := map_dvd _ d.map_dvd_left
    map_dvd_right := map_dvd _ d.map_dvd_right
    map_dvd_map_1 := map_dvd _ d.map_dvd_map_1 }⟩

theorem jacobian_level_reindex [Fintype α] [Fintype β] (V : JacobianSystem α) (e : α ≃ β) {s : ℕ}
    (h : V.jacobian_level_condition s) : (V.reindex_jacobian_system e).jacobian_level_condition s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(Fintype.card_congr e).symm ▸ h1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (totalDegree_rename_le _ _).trans (h2 _).1
  · exact abs_coeff_rename_le e.injective (h2 _).2
  · exact (totalDegree_rename_le _ _).trans h3
  · exact abs_coeff_rename_le e.injective h4

end JacobianSystem

def JacobianSystem.option_jacobian_system (ι : Type) [DecidableEq ι] : JacobianSystem (Option ι) where
  dependent := {none}
  eqn _ := X none
  Δ := 0
  mul_right_compatibility := dvd_zero _

theorem JacobianSystem.canonical_system_separating_integral_element (ι : Type) [DecidableEq ι] :
    (JacobianSystem.option_jacobian_system ι).SeparatingIntegralElement :=
  ⟨{tower_1 := none
    mem_of_tower_constants := Finset.mem_singleton_self _
    degree := 1
    degree_pos := one_pos
    leading := 1
    remainder := 0
    polynomial_identity_2 := by simp [JacobianSystem.option_jacobian_system]
    coefficient_identity_2 := by simp
    evaluation_identity := by
      intro v wed_100
      right
      simpa [JacobianSystem.option_jacobian_system, vars_X] using wed_100
    polynomial_identity := by simp
    denominator := 1
    coefficient_identity := by simp
    exists_cleared_numerator := fun _ => 0
    substitution_identity_1 := by
      intro x hx eva_108
      exact absurd (Finset.mem_singleton.1 hx) eva_108
    polynomial_identity_7 := by
      rintro ⟨x, hx⟩ eva_108
      exact absurd (Finset.mem_singleton.1 hx) eva_108
    discriminant := 1
    polynomial_map_condition := by simp
    integer_coefficient_1 := 0
    integer_coefficient_2 := 1
    exists_integer_of_power_basis_exists_root := by simp [JacobianSystem.option_jacobian_system]
    map_dvd_left := dvd_zero _
    map_dvd_right := dvd_zero _
    map_dvd_map_1 := dvd_zero _ }⟩

theorem JacobianSystem.canonical_system_jacobian_level (ι : Type) [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hcard : Fintype.card ι + 1 ≤ s) : (JacobianSystem.option_jacobian_system ι).jacobian_level_condition s := by
  classical
  refine ⟨by simpa using hcard, fun _ => ⟨?_, fun a => ?_⟩, by simp [JacobianSystem.option_jacobian_system],
    fun a => by simp [JacobianSystem.option_jacobian_system]⟩
  · simp only [JacobianSystem.option_jacobian_system, totalDegree_X]
    omega
  · simp only [JacobianSystem.option_jacobian_system, coeff_X]
    split_ifs
    · simp
      omega
    · simp

end w_arith.AbelianHeights_1
