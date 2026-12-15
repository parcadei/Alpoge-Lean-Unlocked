import P.ModelLiftingPrinciples_M91906
import P.Constants_M77905
import P.DivMemOfMaximalValuation_M21483

noncomputable section

open w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1.FieldLinearIndependence w_arith.Hyperbolic_1.FiniteValuation

namespace w_arith.Hyperbolic_1.Log_1

namespace IntermediateFieldCoefficients_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem linear_independent_of_dual_derivations_1 {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun E : Derivation k K K => E (ξ i)) hg
  simpa [hD] using h

theorem derivation_coefficient_det_formula {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K)
    (D D' : Fin n → Derivation k K K) (T : Matrix (Fin n) (Fin n) K)
    (hT : ∀ j z, D' j z = ∑ m, T j m * D m z) (α : Fin (n + 1) → Fin P) :
    row_100 (augmented_derivation_rows ω ε D') α = T.det * row_100 (augmented_derivation_rows ω ε D) α := by
  have hD' : ∀ j, D' j = ∑ m, T j m • D m := fun j => by
    ext z
    simp [hT]
  have h_loc_21243 : (Matrix.of fun a b => augmented_derivation_rows ω ε D' a (α b)) =
      augment_matrix T * Matrix.of fun a b => augmented_derivation_rows ω ε D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, augment_matrix, augmented_derivation_rows]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, augment_matrix, augmented_derivation_rows, hD']
  rw [row_100, row_100, h_loc_21243, Matrix.det_mul, det_transform_eq]

variable [CharZero k]

theorem exists_nonzero_derivation_minor (h_loc_21568 : dominating_transcendence_basis) (Y : ProjectiveImageCriterion k K) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (hK : HasTrdeg_1 k K n)
    (stable_subspace_of_commuting_span : ∀ D : Fin n → Derivation k K K, LinearIndependent K D →
      ∃ α, row_100 (augmented_derivation_rows ω ε D) α ≠ 0) :
    ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
      derivation_coefficient_condition Y.x ω ε ξ D l ζ := by
  classical
  obtain ⟨h_loc_24935, h_ne_zero_246⟩ := hK
  obtain ⟨padic_field_derivation, hD0⟩ := differential_basis_of_unit_det h_ne_zero_246
  obtain ⟨α0, hα0⟩ := stable_subspace_of_commuting_span padic_field_derivation (linear_independent_of_dual_derivations_1 hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin P) → K := fun p =>
    Y.x p.1 * row_100 (augmented_derivation_rows ω ε padic_field_derivation) p.2
  have h_loc_8439 : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.integral_comparison_eq]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, hlo_136, prime_measure_eq_1, hbasis, hdom⟩ := h_loc_21568 k K _ n z (0, α0) ⟨h_loc_24935, h_ne_zero_246⟩ h_loc_8439 hadj
  obtain ⟨D, hD⟩ := differential_basis_of_unit_det hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => padic_field_derivation j (ζ m.succ / ζ 0)
  have hT : ∀ j w, padic_field_derivation j w = ∑ m, T j m * D m w := fun j w => derivation_eq_sum_log_derivatives hbasis hD (padic_field_derivation j) w
  have dif_105 : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (h_loc_24935 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have h_loc_8800 := derivation_coefficient_det_formula ω ε D padic_field_derivation T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hlo_136 i)
  have com_102 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero prime_measure_eq_1 dif_105, ?_, ?_⟩
  · intro i
    rw [com_102, ← hc i]
    simp only [conjugate_dual_list_criterion, z, h_loc_8800, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).height_one_mul_of_valuation_le_one (T.det)⁻¹
    simp only [z, h_loc_8800] at h
    convert h using 1
    · funext i
      exact com_102 i
    · field_simp

theorem jacobian_smul_wedge_eq_log_wedge {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hξ : IsTranscendenceBasis k ξ) (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    (z : Fin n → K) :
    dyadic_derivation_condition.complement_jacobian D z • wedgeD_1 k n ξ = (∏ i, z i)⁻¹ • wedgeD_1 k n z := by
  rw [wedge_differential_eq_jacobian_smul hξ hD z, smul_smul]
  congr 1
  have h : (Matrix.of fun a i => D a (z i) / z i) =
      Matrix.of fun a i => (z i)⁻¹ * (Matrix.of fun a i => D a (z i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [dyadic_derivation_condition.complement_jacobian, h, Matrix.det_mul_row, Finset.prod_inv_distrib]


theorem projective_derivation_valuation_bound {Y₀ Y : ProjectiveImageCriterion k K} {s d r P : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {ω : Fin P → Derivation k K K →ₗ[K] K}
    {ε : Fin P → K} (hK : HasTrdeg_1 k K n) (hML : derivation_pairing_condition Y₀ Y g d n r ω ε) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} {l : Fin (n + 1) → Fin (Y.M + 1) → (Fin (n + 1) → Fin P) → k}
    {ζ : K} (hN : derivation_coefficient_condition Y.x ω ε ξ D l ζ) {m j : ℕ} {w : K} (hjm : j < m) (hw : w ≠ 0)
    (hS : Wei_100 k Y.x ξ ((r + 1) * m) j w) : IsLogGeneralType_1 g d Y₀.x n := by
  obtain ⟨hξ, hD, hζ, h_loc_7251, -⟩ := hN
  set T : PluriForm_1 k K n m := PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨hK, m, fun i => (w * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hw (by simp [he])) (pow_ne_zero _ hζ))
      (tensor_power_wedge_ne_zero hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have bounded_field_representation_one : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have eva_108 : e i₀ ≠ 0 := fun h => by simp [h] at bounded_field_representation_one
  have hxb := Y.x_ne b
  have hy : ∀ a, Y.x a / Y.x b ∈ O := div_mem_of_maximal_valuation hxb hb
  obtain ⟨z, hz, hc⟩ := hML.2 O hO b hy
  choose c h_mem_1318 h_ne_zero_817 using hc
  set C : K := ∑ a, ∑ α, algebraMap k K (l i₀ a α) * (Y.x a / Y.x b) * c α with hC
  have torsion_points : C ∈ O :=
    sum_mem fun a _ => sum_mem fun α _ => mul_mem (mul_mem (hO _) (hy a)) (h_mem_1318 α)
  have hlo_102 : e i₀ * ζ = C * Y.x b ^ (r + 1) * dyadic_derivation_condition.complement_jacobian D z := by
    rw [← h_loc_7251 i₀]
    simp only [conjugate_dual_list_criterion, h_ne_zero_817, hC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
    ring
  have hW : (e i₀ * ζ) • wedgeD_1 k n ξ = (C * Y.x b ^ (r + 1) / ∏ i, z i) • wedgeD_1 k n z := by
    rw [hlo_102, mul_smul, jacobian_smul_wedge_eq_log_wedge hξ hD z, smul_smul, div_eq_mul_inv]
  have hd : w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one bounded_field_representation_one) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (w * Y.x b ^ ((r + 1) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ bounded_field_representation_one hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have height_bound_prod : ∀ (a : K) (v : ⋀[K]^n (Ω[K⁄k])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • v : PluriForm_1 k K n m) =
        a ^ m • PiTensorProduct.tprod K fun _ : Fin m => v := fun a v => by
    have h := (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => a) fun _ => v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  refine ⟨1, fun _ => w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m * C ^ m, fun _ _ => z,
    fun _ => mul_mem hd (pow_mem torsion_points m), fun _ _ i' => hz i', ?_⟩
  rw [Fin.sum_univ_one]
  beta_reduce
  have h1 : T = ((e i₀ * ζ) ^ m)⁻¹ • (PiTensorProduct.tprod K fun _ : Fin m =>
      (e i₀ * ζ) • wedgeD_1 k n ξ : PluriForm_1 k K n m) := by
    rw [height_bound_prod, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero eva_108 hζ)), one_smul]
  rw [h1, hW, height_bound_prod, smul_smul, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : e i₀ ^ m ≠ 0 := pow_ne_zero _ eva_108
  have h3 : ζ ^ m ≠ 0 := pow_ne_zero _ hζ
  rw [pow_mul, mul_pow, div_pow, mul_pow]
  field_simp

end IntermediateFieldCoefficients_1

open IntermediateFieldCoefficients_1

theorem structural_condition_holds_1 : uniform_bombieri_lang_of_dominating_basis := by
  intro h_loc_21568 k K _ _ _ _ Y₀ Y n s d r P g ω ε hK hML
  obtain ⟨ξ, D, l, ζ, hN⟩ := exists_nonzero_derivation_minor h_loc_21568 Y ω ε hK hML.1
  exact ⟨ξ, D, l, ζ, hN, fun m j w hjm hw hS => projective_derivation_valuation_bound hK hML hN hjm hw hS⟩

end w_arith.Hyperbolic_1.Log_1
