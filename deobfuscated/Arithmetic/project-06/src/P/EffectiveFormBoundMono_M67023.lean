import P.IterateUpperBound_M49271

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V
open w_arith.V.EffectiveForm_1 (Num_100 Lift Bounded_1 Alg_102 FinitelyIndexedField)
open w_arith.V.EffectiveForm_1.Field (Sized_1 subgroup_growth_condition)
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private lemma add_two_le_majorant_1 (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma ite_103 (hG : Num_100 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_le_majorant_1 hG (G^[i] b)
  omega

private lemma iterate_le_size_add_mul (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  ((hG.1.iterate i) hb).trans (monotone_nat_of_le_succ (fun k => ite_103 hG k b') hij)

private lemma iterate_succ_arithmetic_bounds (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have ten_101 : x ^ y ≤ G m := calc
    x ^ y ≤ (m + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  have hsq : (m + 2) * (m + 2) ≤ G m := calc
    (m + 2) * (m + 2) = (m + 2) ^ 2 := (sq _).symm
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  exact ⟨by nlinarith, (Nat.mul_le_mul hx hy).trans (by nlinarith), ten_101, hG.1 hx⟩

private lemma lifted_filtration_mono (hG : Num_100 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_le_size_add_mul hG hij le_rfl)

end Bounds

section CommonModulusApproximation_1

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := h
  exact ⟨H, h0, effective_form_bound_mono hb hg, hH⟩

private lemma finset_bound_mono {τ K : Type} [Field K] {y : τ → K} {S : Finset K} {g g' : ℕ} (h : subgroup_growth_condition g y S) (hg : g ≤ g') :
    subgroup_growth_condition g' y S :=
  ⟨h.1.trans hg, fun x hx => alg_111 (h.2 x hx) hg⟩

private lemma subgroup_growth_subset {τ K : Type} [Field K] {y : τ → K} {S T : Finset K} {g : ℕ} (h : subgroup_growth_condition g y S) (hT : T ⊆ S) :
    subgroup_growth_condition g y T :=
  ⟨(Finset.card_le_card hT).trans h.1, fun x hx => h.2 x (hT hx)⟩

private lemma subgroup_growth_union {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {S T : Finset K} {g g' : ℕ}
    (hS : subgroup_growth_condition g y S) (hT : subgroup_growth_condition g' y T) : subgroup_growth_condition (g + g') y (S ∪ T) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hS.1 hT.1), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  exacts [alg_111 (hS.2 x h) (Nat.le_add_right _ _), alg_111 (hT.2 x h) (Nat.le_add_left _ _)]

private lemma sized_mono {g g' : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : Sized_1 g X y c w) (hg : g ≤ g') : Sized_1 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_111 (h.size.1 j) hg,
    fun l => alg_111 (h.size.2.1 l) hg, fun i => alg_111 (h.size.2.2 i) hg⟩

private lemma arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : bounded_field_coordinates e r t) (he : e ≤ e') : bounded_field_coordinates e' r t := by
  obtain ⟨H, h0, hd, hc, hH⟩ := h
  exact ⟨H, h0, hd.trans he, hc, hH⟩

end CommonModulusApproximation_1

section Values
variable {K F : Type} [Field K] [Field F]

private lemma val_eq_hom_of_mem (z : FieldValuedPoint K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold FieldValuedPoint.val; simp [h]

private lemma place_val_zero (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]; exact map_zero z.φ

private lemma val_100 (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem _)]; exact map_one z.φ

private lemma specialization_bound_of_alg_size (z : FieldValuedPoint K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [val_eq_hom_of_mem z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma coordinate_ne_zero_of_jacobian_1 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {v : ι → K} (h : der_108 d v ≠ 0) (i : ι) : v i ≠ 0 := by
  intro hi
  apply h
  unfold der_108
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private lemma ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma exists_finite_orbit_approximation (exists_bihomogeneous_coordinates : dedekind_factorial_bound_context_condition) {G : ℕ → ℕ} (hG : Num_100 G) (gate : iterate_bound_intermediate_field_condition G) {g : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ μ : Type}
    [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K} {c : γ → X.K} {w : μ → X.K} (hS : Sized_1 g X y c w)
    (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g) (hξ : ∀ β i, Alg_102 g y (ξ β i))
    (eva_108 : ∀ β, der_108 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, subgroup_growth_condition (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : FieldValuedPoint X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → recursive_complexity_bound (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          bounded_field_coordinates (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ blo_104 _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (der_108 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [der_108, Matrix.det_isEmpty, val_100]
    have h0 : adelic_height (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by simp [adelic_height]
    rw [h1, h0] at hle
    have hg₁ : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
    have prime_bound_le : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg₁ (not_lt.1 h)
      linarith
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have differential_eq : (2 : ℝ) ≤ G g₂ := by exact_mod_cast (by omega : 2 ≤ g₂ + 2).trans (add_two_le_majorant_1 hG g₂)
    have h_loc_16021 : 0 < J := lt_of_lt_of_le (by linarith) (((exists_bihomogeneous_coordinates F).2.2.1 (G g₂)).trans blo_104)
    have := mul_pos (mul_pos prime_bound_le hd) h_loc_16021
    linarith
  · exact gate g X τ γ μ y c w hS hs B ξ hB hξ eva_108

private lemma finite_scale_estimate {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) :
    (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) ≤ G^[6] g ∧
    G g + G (G g) + G (g + g * (g + 1) ^ g) + G (G (g + g * (g + 1) ^ g)) + (2 * (g * g + g) + G g) ≤ G^[8] g ∧
    g + g * (g + 1) ^ g + 2 * (g + 1) + G (G (g + g * (g + 1) ^ g)) * (g + 1) ≤ G^[8] g := by
  have analytic_at_of_local_condition : ∀ k, g ≤ G^[k] g := fun k => lifted_filtration_mono hG (i := 0) (le_refl g) (Nat.zero_le k)
  have l1 : g + 1 ≤ G^[1] g := by have := add_two_le_majorant_1 hG g; exact (by omega : g + 1 ≤ g + 2).trans this
  have length_sq_le : ∀ k, 1 ≤ k → G g ≤ G^[k] g := fun k hk => lifted_filtration_mono hG (i := 1) (le_refl (G g)) hk
  have exists_square_decomposition_of_quartic : G (G g) ≤ G^[2] g := le_rfl
  have exi_119 : g + g * (g + 1) ^ g ≤ G^[4] g :=
    (iterate_succ_arithmetic_bounds hG (analytic_at_of_local_condition 3) (iterate_succ_arithmetic_bounds hG (analytic_at_of_local_condition 2) (iterate_succ_arithmetic_bounds hG l1 (analytic_at_of_local_condition 1)).2.2.1).2.1).1
  have exists_affine_fourth_power_repr : G (G (g + g * (g + 1) ^ g)) ≤ G^[6] g := (iterate_succ_arithmetic_bounds hG (iterate_succ_arithmetic_bounds hG exi_119 exi_119).2.2.2 (iterate_succ_arithmetic_bounds hG exi_119 exi_119).2.2.2).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · have a2 := (iterate_succ_arithmetic_bounds hG (iterate_succ_arithmetic_bounds hG (length_sq_le 2 (by omega)) exists_square_decomposition_of_quartic).2.1 (lifted_filtration_mono hG l1 (by omega : 1 ≤ 3))).2.1
    have a3 := (iterate_succ_arithmetic_bounds hG (length_sq_le 4 (by omega)) a2).1
    have le_one_sub_inv_mul := (iterate_succ_arithmetic_bounds hG (lifted_filtration_mono hG l1 (by omega : 1 ≤ 4)) (lifted_filtration_mono hG l1 (by omega : 1 ≤ 4))).1
    have iterate_two_pow_le_ack := (iterate_succ_arithmetic_bounds hG a3 le_one_sub_inv_mul).2.1
    convert iterate_two_pow_le_ack using 2; ring
  · have a1 := (iterate_succ_arithmetic_bounds hG (length_sq_le 2 (by omega)) exists_square_decomposition_of_quartic).1
    have a3 := (iterate_succ_arithmetic_bounds hG (lifted_filtration_mono hG a1 (by omega : 3 ≤ 5)) (iterate_succ_arithmetic_bounds hG exi_119 exi_119).2.2.2).1
    have le_one_sub_inv_mul := (iterate_succ_arithmetic_bounds hG a3 exists_affine_fourth_power_repr).1
    have blm_100 := (iterate_succ_arithmetic_bounds hG (iterate_succ_arithmetic_bounds hG (analytic_at_of_local_condition 1) (analytic_at_of_local_condition 1)).2.1 (analytic_at_of_local_condition 2)).1
    have par_102 := (iterate_succ_arithmetic_bounds hG (iterate_succ_arithmetic_bounds hG blm_100 blm_100).1 (length_sq_le 4 (by omega))).1
    have c1 := (iterate_succ_arithmetic_bounds hG le_one_sub_inv_mul (lifted_filtration_mono hG par_102 (by omega : 5 ≤ 7))).1
    convert c1 using 2; ring
  · have a2 := (iterate_succ_arithmetic_bounds hG (lifted_filtration_mono hG exi_119 (by omega : 4 ≤ 6)) (lifted_filtration_mono hG (iterate_succ_arithmetic_bounds hG l1 l1).1 (by omega : 2 ≤ 6))).1
    have a3 := (iterate_succ_arithmetic_bounds hG exists_affine_fourth_power_repr (lifted_filtration_mono hG l1 (by omega : 1 ≤ 6))).2.1
    have le_one_sub_inv_mul := (iterate_succ_arithmetic_bounds hG a2 a3).1
    convert le_one_sub_inv_mul using 2; ring

theorem uniform_point_condition_of_lift : uniform_point_condition_1 := by
  intro exists_bihomogeneous_coordinates compare G G' hL h_loc_2020 exists_bounded_rational_representation contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n aev_100 T₀ hT B _ u
    hnB hu hj
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have h_le_7478 : g + 2 ≤ G^[1] g := add_two_le_majorant_1 hG g
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  obtain ⟨ψ, S, h_arg_11418, hFc, h_arg_2137, h_arg_8661, hcon⟩ := contraction g X τ γ μ y c w hS K₀ hfg ι n aev_100 T₀ hT B u hnB hu hj
  have h_mem_2241 : subgroup_growth_condition (G g) y S := subgroup_growth_subset hFc h_arg_8661
  obtain ⟨h_arg_9210, dimension_eq, hR1⟩ := exists_bounded_rational_representation E (G g) γ c S
    ⟨by change card τ ≤ G^[1] g; omega, by change card γ ≤ G^[1] g; omega,
      fun j => alg_111 (hS.size.1 j) (by change g ≤ G^[1] g; omega)⟩ h_mem_2241
    (fun f hf => hS.base ▸ h_arg_2137 f hf)
  let B' := {p : B × (Fin X.s → Fin n) // der_108 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}
  let ξ : B' → Fin X.s → X.K := fun p => ι ∘ u p.1.1 ∘ p.1.2
  have h_loc_9611 := finite_scale_estimate hG g
  set symmetric_shear_conjugation := g + g * (g + 1) ^ g
  have h_ne_zero_1284 : g ≤ symmetric_shear_conjugation := Nat.le_add_right _ _
  have hB' : card B' ≤ symmetric_shear_conjugation := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : n ^ X.s ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : card B ≤ g := by omega
    calc card B * n ^ X.s ≤ g * (g + 1) ^ g := Nat.mul_le_mul h2 h1
      _ ≤ symmetric_shear_conjugation := Nat.le_add_left _ _
  obtain ⟨h_arg_12116, hFg, hgate⟩ := exists_finite_orbit_approximation exists_bihomogeneous_coordinates hG gate (sized_mono hS h_ne_zero_1284) B' ξ hB'
    (fun β i => alg_111 (hu _ _) h_ne_zero_1284) (fun β => β.2)
  have h_le_4982 : symmetric_shear_conjugation ≤ G symmetric_shear_conjugation := by have := add_two_le_majorant_1 hG symmetric_shear_conjugation; omega
  obtain ⟨h_arg_8462, dimension_eq_1, h_le_389⟩ := exists_bounded_rational_representation E (G symmetric_shear_conjugation) (γ ⊕ μ) (Sum.elim c w) h_arg_12116
    ⟨by change card τ ≤ G symmetric_shear_conjugation; omega, by rw [Fintype.card_sum]; omega, fun l => by
      rcases l with j | l
      exacts [alg_111 (hS.size.1 j) (by omega), alg_111 (hS.size.2.1 l) (by omega)]⟩ hFg
    (fun f _ => by rw [hS.top]; exact IntermediateField.mem_top)
  let V : Finset X.K := Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
    Finset.univ.image (fun a => ι (der_108 aev_100 (u a)))
  have h_loc_10340 : ∀ a i, ι (u a i) ∈ V := fun a i => Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun q : B × Fin n => ι (u q.1 q.2)) (Finset.mem_univ (a, i)))
  have h_loc_652 : ∀ a, ι (der_108 aev_100 (u a)) ∈ V := fun a => Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a => ι (der_108 aev_100 (u a))) (Finset.mem_univ a))
  have polynomial_degree_condition_holds_11 : ∀ x ∈ V, Alg_102 g y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exacts [hu q.1 q.2, (hj q).2]
  have hVc : V.card ≤ g * g + g := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_image_le).trans ?_)
      ((Finset.card_image_le).trans ?_))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Finset.card_univ]; omega
  have h_loc_24323 : subgroup_growth_condition (2 * (g * g + g) + G g) y (V ∪ V.image (·⁻¹)) := by
    refine ⟨(Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := V) (f := (·⁻¹)); omega),
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact alg_111 (polynomial_degree_condition_holds_11 x h) (by omega)
    · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.1 h
      exact alg_111 (h_loc_2020.1 E g x x (polynomial_degree_condition_holds_11 x hxV) (polynomial_degree_condition_holds_11 x hxV)).2.2.2.1 (by omega)
  set g₁ := symmetric_shear_conjugation + 2 * (g + 1) + G (G symmetric_shear_conjugation) * (g + 1)
  have h_loc_15553 : G g + G (G g) + G symmetric_shear_conjugation + G (G symmetric_shear_conjugation) + (2 * (g * g + g) + G g) ≤ G' g :=
    h_loc_9611.2.1.trans ((iterate_le_size_add_mul hG (by omega : 8 ≤ 99) le_rfl).trans (hL.2 g))
  have count_le_succ_height_mul_pi : g₁ ≤ G^[8] g := h_loc_9611.2.2
  have hG₁ : G g₁ ≤ G' g :=
    ((iterate_succ_arithmetic_bounds hG count_le_succ_height_mul_pi count_le_succ_height_mul_pi).2.2.2).trans ((iterate_le_size_add_mul hG (by omega : 9 ≤ 99) le_rfl).trans (hL.2 g))
  refine ⟨h_arg_11418 ∪ h_arg_9210 ∪ h_arg_12116 ∪ h_arg_8462 ∪ (V ∪ V.image (·⁻¹)),
    finset_bound_mono (subgroup_growth_union (subgroup_growth_union (subgroup_growth_union (subgroup_growth_union hFc dimension_eq) hFg) dimension_eq_1) h_loc_24323) h_loc_15553, ?_⟩
  intro F _ _ g' r hg' hr z J hz blo_104 h_loc_7048 h_le_8654 a b hab
  have bounded_integral_weighted_coeff : ∀ f ∈ h_arg_11418, f ∈ z.A := fun f h => hz f (by simp [h])
  have coordinate_height_bound_one : ∀ f ∈ h_arg_9210, f ∈ z.A := fun f h => hz f (by simp [h])
  have h_mem_2380 : ∀ f ∈ h_arg_12116, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz2 : ∀ f ∈ h_arg_8462, f ∈ z.A := fun f h => hz f (by simp [h])
  have hzV : ∀ x ∈ V, x ∈ z.A ∧ x⁻¹ ∈ z.A := fun x hx =>
    ⟨hz x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
      hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
  have hgg' : g ≤ g' := hg'
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM2 : 2 ≤ G' g' := by
    have := add_two_le_majorant_1 hG g'
    exact (by omega : 2 ≤ g' + 2).trans (this.trans ((iterate_le_size_add_mul hG (by omega : 1 ≤ 99) le_rfl).trans (hL.2 g')))
  set M : ℝ := (G' g' : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ G' g')
  have h_loc_9014 : M ≤ J := ((exists_bihomogeneous_coordinates F).2.2.1 (G' g')).trans blo_104
  have hJ1 : 1 ≤ J := hM1.trans h_loc_9014
  have h_le_529 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    (le_mul_of_one_le_left (ht_nonneg_of_number_field _) hM1).trans (h_loc_7048 j)
  have h_le_6154 : M * ∑ j, ht (z.val (c j)) ≤ g * J := by
    rw [Finset.mul_sum]
    calc ∑ j, M * ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_loc_7048 j
      _ = card γ * J := by simp
      _ ≤ g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : card γ ≤ g)) (by linarith)
  have hle_101 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hRS : ∀ f ∈ S, M * ht (z.val f) ≤ G (G g) * (g + 1) * J := fun f hf => by
    have h := hR1 F z coordinate_height_bound_one f hf
    calc M * ht (z.val f) ≤ M * (G (G g) * (1 + ∑ j, ht (z.val (c j)))) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = G (G g) * (M + M * ∑ j, ht (z.val (c j))) := by ring
      _ ≤ G (G g) * (J + g * J) := mul_le_mul_of_nonneg_left (by linarith) hle_101
      _ = G (G g) * (g + 1) * J := by ring
  have h_loc_5342 : M * ∑ k : S, ht (z.val k) ≤ G g * (G (G g) * (g + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ k : S, M * ht (z.val k) ≤ ∑ _k : S, G (G g) * (g + 1) * J :=
          Finset.sum_le_sum fun k _ => hRS k k.2
      _ = S.card * (G (G g) * (g + 1) * J) := by simp
      _ ≤ G g * (G (G g) * (g + 1) * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_2241.1) (by positivity)
  have h_loc_4700 : ((G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast h_loc_9611.1.trans ((iterate_le_size_add_mul hG (by omega : 6 ≤ 99) hgg').trans (hL.2 g'))
  have h_loc_18716 : (G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)) ≤ J := by
    have hN : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    have h1 : M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1))) ≤ M * J := by
      calc M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)))
          = (M * G g + M * ∑ k : S, ht (z.val k)) * (2 * (g + 1)) := by ring
        _ ≤ (G g * J + G g * (G (G g) * (g + 1) * J)) * (2 * (g + 1)) := by
          have e1 : M * G g ≤ G g * J := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_loc_9014 hN
          exact mul_le_mul_of_nonneg_right (add_le_add e1 h_loc_5342) (by positivity)
        _ = (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) * J := by ring
        _ ≤ M * J := mul_le_mul_of_nonneg_right h_loc_4700 (by linarith)
    exact le_of_mul_le_mul_left h1 (by linarith)
  obtain ⟨a', b', hab'⟩ := compare F B B' (Fin n) (Fin X.s) S (fun β => z.val (ι (der_108 aev_100 (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i))
    (fun k => z.val k) (z.val ψ) (G g) (hcon F z bounded_integral_weighted_coeff).1
    (fun β => specialization_bound_of_alg_size z ((map_ne_zero ι).mpr (hj β).1) (hzV _ (h_loc_652 β)).1 (hzV _ (h_loc_652 β)).2)
    (fun β i => specialization_bound_of_alg_size z ((map_ne_zero ι).mpr (coordinate_ne_zero_of_jacobian_1 (hj β).1 i)) (hzV _ (h_loc_10340 β i)).1
      (hzV _ (h_loc_10340 β i)).2)
    (fun v m hm hk β => by
      obtain ⟨e, eva_108, h1, h2⟩ := (hcon F z bounded_integral_weighted_coeff).2 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => eva_108 (by rw [show der_108 X.D (ι ∘ u β ∘ e) = 0 from h0, place_val_zero])⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  set exists_uniform_analytic_curve := adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a' b'
  have pairing_sub_left : 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J ≤ exists_uniform_analytic_curve := by
    have hg1 : (0 : ℝ) ≤ g + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hab' hg1
    have h2 := mul_le_mul_of_nonneg_left h_loc_18716 hd.le
    have h3 : (finrank ℚ F : ℝ) * J ≤ 2 * (g + 1) * exists_uniform_analytic_curve := by linear_combination 2 * hab + 2 * h1 + h2
    rw [show 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J = finrank ℚ F * J / (2 * (g + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hG₂ : G (g₁ + g') ≤ G' g' := by
    have a1 := (iterate_succ_arithmetic_bounds hG (count_le_succ_height_mul_pi.trans (iterate_le_size_add_mul hG le_rfl hgg')) (lifted_filtration_mono hG (le_refl g') (by omega : 0 ≤ 8))).1
    exact (iterate_succ_arithmetic_bounds hG a1 a1).2.2.2.trans ((iterate_le_size_add_mul hG (by omega : 10 ≤ 99) le_rfl).trans (hL.2 g'))
  have h_loc_20217 : (G (g₁ + g') : ℝ) ≤ M := by rw [hM]; exact_mod_cast hG₂
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hrel := hgate g₁ (1 / (2 * ((g : ℝ) + 1))) ((G (G symmetric_shear_conjugation) * (g + 1) : ℕ) : ℝ) (by omega)
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * (g + 1) ≤ g₁))
    (by exact_mod_cast (by omega : G (G symmetric_shear_conjugation) * (g + 1) ≤ g₁))
    F (g₁ + g') r (by omega)
    (by push_cast; rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁) hr0.le])
    z J h_mem_2380
    (((exists_bihomogeneous_coordinates F).2.1 _ _ hG₂).trans blo_104)
    (fun j => le_trans (mul_le_mul_of_nonneg_right h_loc_20217 (ht_nonneg_of_number_field _)) (h_loc_7048 j))
    (fun f hf => by
      have h := h_le_389 F z hz2 f hf
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have aev_102 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
        calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_le_529 j
          _ = card γ * J := by simp
      have hlo_119 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
        calc ∑ l, ht (z.val (w l)) ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => h_le_8654 l
          _ = card μ * J := by simp
      have h_loc_12657 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
      have hH : (0 : ℝ) ≤ G (G symmetric_shear_conjugation) := Nat.cast_nonneg _
      push_cast
      calc ht (z.val f) ≤ G (G symmetric_shear_conjugation) * (1 + (∑ j, ht (z.val (c j)) + ∑ l, ht (z.val (w l)))) := h
        _ ≤ G (G symmetric_shear_conjugation) * ((g + 1) * J) := by
          have h4 : ((card γ : ℝ) + card μ) * J ≤ g * J := mul_le_mul_of_nonneg_right h_loc_12657 (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hH
        _ = G (G symmetric_shear_conjugation) * (g + 1) * J := by ring)
    a' b' pairing_sub_left
  exact arithmetic_tuple_bound_mono hrel hG₁

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
