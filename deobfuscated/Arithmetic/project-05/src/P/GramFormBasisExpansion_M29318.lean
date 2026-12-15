module
public import P.HomogeneousMatrixRelation_M60749

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial GeneratedCotangent_1

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
  {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousMatrixFamily ρ} {Z : PointedFieldExtension k r}

theorem closed_form_basis_criterion
    (h_loc_19016 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.gram_form_eq_quadratic_of_sum ω a δ') - δ' (Z.gram_form_eq_quadratic_of_sum ω a δ) = Z.gram_form_eq_quadratic_of_sum ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  rw [PointedFieldExtension.derivation_eq_sum_basis_coordinates δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← h_loc_19016]
  simp only [hδ]
  split_ifs <;> simp

theorem closed_form_dual_basis_identity
    (h_loc_19016 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.gram_form_eq_quadratic_of_sum ω a δ') - δ' (Z.gram_form_eq_quadratic_of_sum ω a δ) = Z.gram_form_eq_quadratic_of_sum ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = δ q (Z.gram_form_eq_quadratic_of_sum ω a (δ p)) := by
  have h := h_loc_19016 a (δ p) (δ q)
  have h0 : Z.gram_form_eq_quadratic_of_sum ω a 0 = 0 := by simp [PointedFieldExtension.gram_form_eq_quadratic_of_sum]
  rw [closed_form_basis_criterion h_loc_19016 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

private theorem smooth_presentation_descent {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (PointedFieldExtension.derivation_eq_sum_basis_coordinates δ hδ X)

private theorem gram_form_basis_expansion {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.gram_form_eq_quadratic_of_sum ω a X = ∑ p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) X * Z.gram_form_eq_quadratic_of_sum ω a (δ p) := by
  have h := congrArg (Z.differential_component ω a) (PointedFieldExtension.derivation_eq_sum_basis_coordinates δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, PointedFieldExtension.derivation_form_eq_gram_form] using h

theorem closed_form_dual_derivation_relation
    (h_loc_19016 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.gram_form_eq_quadratic_of_sum ω a δ') - δ' (Z.gram_form_eq_quadratic_of_sum ω a δ) = Z.gram_form_eq_quadratic_of_sum ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (hlo_136 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (h_loc_5765 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0)
    (h_loc_4065 : ∀ i j, Z.gram_form_eq_quadratic_of_sum ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.gram_form_eq_quadratic_of_sum ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) (V j) * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0 := fun j a q => by
    rw [← smooth_presentation_descent δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.gram_form_eq_quadratic_of_sum ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.gram_form_eq_quadratic_of_sum ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.gram_form_eq_quadratic_of_sum ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.gram_form_eq_quadratic_of_sum ω (P i) (δ p), fun _ _ => rfl⟩
  have h_loc_2409 : ∀ j p, Z.gram_form_eq_quadratic_of_sum ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (hlo_136 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have h_loc_12326 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h_loc_4065 i j, gram_form_basis_expansion δ hδ (P i) (V j)]
    simp only [hH, h_loc_2409, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_diff_65 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [smooth_presentation_descent δ hδ]
    exact h_loc_5765 _ (hu c) s p
  have h_le_6023 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, h_diff_65, hV]
  have h_loc_10450 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => derivation_left_inverse_eq_zero (V c) (mul_eq_one_comm.mp h_loc_12326) (h_le_6023 c) s j
  have h_loc_15747 : ∀ i j a, V i (Z.gram_form_eq_quadratic_of_sum ω a (V j)) = 0 := fun i j a => by
    rw [gram_form_basis_expansion δ hδ a (V j)]
    simp [h_loc_2409, Finset.sum_mul, Derivation.leibniz, h_loc_10450, h_diff_65, hV]
  refine ⟨fun i j => ?_, h_loc_15747⟩
  rw [PointedFieldExtension.derivation_eq_sum_basis_coordinates δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← h_loc_19016 (I₀ p) (V i) (V j), h_loc_15747, h_loc_15747, sub_zero, zero_smul]

theorem cotangent_frame_of_det_ne_zero (h_loc_23403 : dedekind_number_field_condition_5)
    (h_loc_19016 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.gram_form_eq_quadratic_of_sum ω a δ') - δ' (Z.gram_form_eq_quadratic_of_sum ω a δ) = Z.gram_form_eq_quadratic_of_sum ω a ⁅δ, δ'⁆)
    (I₀ : Fin Z.n → Fin ω.g) (hI₀ : Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.tangent_minor_cross_identity ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.tangent_minor_cross_identity ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.tangent_minor_cross_identity ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.tangent_minor_cross_identity ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.tangent_minor_cross_identity ω I₀ I) = 0) →
        (∀ i j, Z.gram_form_eq_quadratic_of_sum ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.gram_form_eq_quadratic_of_sum ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, h_lt_762, h_loc_3417⟩ := exists_coordinate_derivation_basis_1 Z.D (Z.differential_component ω) I₀ hI₀
  have prime_measure_eq_3 : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have log_height_rat_cast_le_1 : ∀ I, Z.tangent_minor_cross_identity ω I₀ I = (Matrix.of fun i p => Z.gram_form_eq_quadratic_of_sum ω (I i) (δ p)).det := h_lt_762
  have com_102 : ∀ a p, Z.gram_form_eq_quadratic_of_sum ω a (δ p) = Z.tangent_minor_cross_identity ω I₀ (Function.update I₀ p a) :=
    fun a p => (h_loc_3417 a p).trans (log_height_rat_cast_le_1 _).symm
  set N := derivation_coordinate_span (fun p => δ p) fun matrix_relation_of_mem : Fin ω.g × Fin Z.n => Z.gram_form_eq_quadratic_of_sum ω matrix_relation_of_mem.1 (δ matrix_relation_of_mem.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h matrix_relation_of_mem => h matrix_relation_of_mem.1 matrix_relation_of_mem.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (closed_form_basis_criterion h_loc_19016 δ prime_measure_eq_3 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v wed_100 u hu
    rw [hmem] at wed_100 hu ⊢
    exact h_loc_23403 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.gram_form_eq_quadratic_of_sum ω t (δ q)) hcomm
      (fun t p q => closed_form_dual_basis_identity h_loc_19016 δ prime_measure_eq_3 t p q) v u wed_100 hu
  obtain ⟨m, e, σ, heN, h_loc_19121, hlo_136, h_loc_5765⟩ := exists_adapted_derivation_family (fun p => δ p) N hN
  have h_loc_12334 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => hlo_136 u ((hmem u).2 hu)
  have hfin := PointedFieldExtension.tangent_minor_identity δ log_height_rat_cast_le_1 com_102 e σ (fun s => (hmem _).1 (heN s)) h_loc_19121 h_loc_12334
  obtain ⟨c, R, h_arg_9065, h_arg_12252⟩ :=
    exists_independent_subfamily_same_kernel fun I => derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ I)
  have exists_det_difference_representation : (⨅ i, LinearMap.ker (derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, derivation_pairing_apply] at hX ⊢
    · exact h_arg_12252 X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := exists_nonsingular_column_selection Z.D
    (fun i => derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ (R i))) h_arg_9065 (by rw [exists_det_difference_representation, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => h_arg_12252 X hX I, fun P V hV h_loc_4065 => ?_⟩
  · refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine is_algebraic_of_derivations_vanish _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (PointedFieldExtension.kills_field_iff_kills_minors I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact closed_form_dual_derivation_relation h_loc_19016 δ prime_measure_eq_3 e σ h_loc_12334
      (fun u hu => h_loc_5765 u ((hmem u).2 hu)) P V
      (fun j => (PointedFieldExtension.tangent_minor_update δ log_height_rat_cast_le_1 com_102 (V j)).1 (hV j)) h_loc_4065

end Corollaries_1.LogCotangent_1
