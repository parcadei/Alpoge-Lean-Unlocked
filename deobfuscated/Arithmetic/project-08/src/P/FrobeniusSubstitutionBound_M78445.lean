module
public import P.WeierstrassCurveOfJParameter_M49856

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Polynomial

open Classical in
private theorem map_weierstrass_curve_of_j_parameter {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_of_j_parameter j₀ t).map f = weierstrass_curve_of_j_parameter j₀ (f t) := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> ext <;> simp [map_ofNat]

open Classical in
private theorem special_j_curve_base_change {R S : Type} [Field R] [Field S] [Algebra R S]
    (j₀ : ℤ) : (weierstrass_curve_of_j_parameter j₀ (0 : R)).baseChange S = weierstrass_curve_of_j_parameter j₀ (0 : S) := by
  rw [baseChange, map_weierstrass_curve_of_j_parameter, map_zero]

open Classical in
private theorem special_j_discriminant_ne_zero {K : Type} [Field K] [CharZero K] {j₀ : ℤ}
    (hj : j₀ = 0 ∨ j₀ = 1728) : (weierstrass_curve_of_j_parameter j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    simp [weierstrass_curve_of_j_parameter, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem eq_or_eq_neg_of_x_eq_2 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
  rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 h with hy | hy
  · left
    subst h hy
    rfl
  · right
    subst h hy
    rfl

open Classical in
private theorem prime_nsmul_vector {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

open Classical in
private theorem special_division_polynomial_separable (hB : torsion_basis_product_formula) (hR : odd_torsion_iff_pre_psi_vanishes) {j₀ : ℤ}
    {p : ℕ} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((weierstrass_curve_of_j_parameter j₀ (0 : ℚ)).preΨ p).Separable := by
  have := Fact.mk hp
  set W := weierstrass_curve_of_j_parameter j₀ (0 : ℚ) with hW
  obtain ⟨e, ⟨hinj, -⟩, -⟩ := hB ℚ W p (special_j_discriminant_ne_zero hj) (by omega)
  set padic_matrix_set_transform := AlgebraicClosure ℚ
  have : CharZero padic_matrix_set_transform := (RingHom.charZero_iff (algebraMap ℚ padic_matrix_set_transform).injective).1 inferInstance
  set f := (W.baseChange padic_matrix_set_transform).preΨ p with hf
  have h_loc_9543 : f = (W.preΨ p).map (algebraMap ℚ padic_matrix_set_transform) := map_preΨ _ _ _
  have hp0 : ((p : ℤ) : padic_matrix_set_transform) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := preΨ_ne_zero _ hp0
  have exists_weighted_homogeneous_monic_relation : f.natDegree = (p ^ 2 - 1) / 2 := by
    rw [hf, natDegree_preΨ _ hp0]
    have : ¬ Even (p : ℤ) := by
      rw [Int.not_even_iff_odd]
      exact_mod_cast hodd
    simp [this]
  have hΔ : (W.baseChange padic_matrix_set_transform).Δ ≠ 0 := by
    rw [hW, special_j_curve_base_change]
    exact special_j_discriminant_ne_zero hj
  have scaled_root_bound : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (e v).xRep 0 ∈ f.roots.toFinset := by
    intro v wed_100
    have eva_108 : e v ≠ 0 := fun h => wed_100 (hinj (h.trans (map_zero e).symm))
    have h_loc_5765 : p • e v = 0 := by rw [← map_nsmul, prime_nsmul_vector, map_zero]
    have := (hR padic_matrix_set_transform (W.baseChange padic_matrix_set_transform) (e v) p hΔ hodd (by exact_mod_cast hp0) eva_108).1 h_loc_5765
    rw [Multiset.mem_toFinset, mem_roots eq_zero_of_rat_mul_integral]
    exact this
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0
  have hs : s.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have hlo_133 : ∀ b ∈ s.image (fun v => (e v).xRep 0),
      (s.filter (fun a => (e a).xRep 0 = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨v, wed_100, rfl⟩ := Finset.mem_image.1 hb
    have height_cons_one_le_sum : v ≠ 0 := (Finset.mem_erase.1 wed_100).1
    have hsub : s.filter (fun a => (e a).xRep 0 = (e v).xRep 0) ⊆ {v, -v} := by
      intro u hu
      obtain ⟨hus, h_loc_24253⟩ := Finset.mem_filter.1 hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.1 hus).1
      have eva_108 : ∀ z : Fin 2 → ZMod p, z ≠ 0 → e z ≠ 0 :=
        fun z hz h => hz (hinj (h.trans (map_zero e).symm))
      rcases eq_or_eq_neg_of_x_eq_2 (eva_108 u hu0) (eva_108 v height_cons_one_le_sum) h_loc_24253 with h | h
      · simp [hinj h]
      · rw [← map_neg] at h
        simp [hinj h]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have h_loc_18314 := Finset.card_le_mul_card_image s 2 hlo_133
  have h_loc_2541 : (s.image (fun v => (e v).xRep 0)).card ≤ f.roots.toFinset.card := by
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨v, wed_100, rfl⟩ := Finset.mem_image.1 hb
    exact scaled_root_bound v (Finset.mem_erase.1 wed_100).1
  have h1 := Multiset.toFinset_card_le f.roots
  have h2 := card_roots' f
  have heq : f.roots.toFinset.card = f.roots.card := by omega
  have h_loc_15752 := Multiset.toFinset_card_eq_card_iff_nodup.1 heq
  have hsep := (nodup_roots_iff_of_splits eq_zero_of_rat_mul_integral (IsAlgClosed.splits f)).1 h_loc_15752
  rw [h_loc_9543] at hsep
  exact (separable_map (algebraMap ℚ padic_matrix_set_transform)).1 hsep

open Classical in
private theorem special_division_polynomial_map {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (n : ℤ) :
    (weierstrass_curve_of_j_parameter j₀ (0 : K)).preΨ n =
      ((weierstrass_curve_of_j_parameter j₀ (0 : ℚ)).preΨ n).map (algebraMap ℚ K) := by
  rw [← map_preΨ, ← baseChange, special_j_curve_base_change]

open Classical in
private theorem eval_of_nested_relation (hB : torsion_basis_product_formula) (hR : odd_torsion_iff_pre_psi_vanishes)
    {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {p : ℕ}
    {P : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) :
    ((weierstrass_curve_of_j_parameter j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 := by
  have eva_108 : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have h_loc_5765 : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hx := (hR K _ P p (special_j_discriminant_ne_zero hj) hodd (by exact_mod_cast hp.ne_zero)
    eva_108).1 h_loc_5765
  have hsep : ((weierstrass_curve_of_j_parameter j₀ (0 : K)).preΨ p).Separable := by
    rw [special_division_polynomial_map]
    exact (special_division_polynomial_separable hB hR hj hp h5).map
  exact hsep.eval₂_derivative_ne_zero (RingHom.id K) hx

open Classical in
private noncomputable def affine_point_coordinates_1 {E : Type} [Field E] {W : WeierstrassCurve E} :
    W.toAffine.Point → Finset E
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem frobenius_substitution_bound {K : Type} [Field K] (W : WeierstrassCurve K)
    (M : IntermediateField K (AlgebraicClosure K))
    (T : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hT : ∀ z ∈ affine_point_coordinates_1 T, z ∈ M) :
    ∃ Q : (W.baseChange M).toAffine.Point, Affine.Point.map (W' := W) M.val Q = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hx : x ∈ M := hT x (by simp [affine_point_coordinates_1])
    have hy : y ∈ M := hT y (by simp [affine_point_coordinates_1])
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩
      ((Affine.baseChange_nonsingular (W := W) (f := M.val) M.val.injective ⟨x, hx⟩
        ⟨y, hy⟩).1 h),
      rfl⟩

open Classical in
private theorem root_eq_one_of_positive_order {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

open Classical in
private theorem exceptional_invariant_torsion_bound (hB : torsion_basis_product_formula) (hS : division_polynomial_and_torsion_unit_conditions)
    {K : Type} [Field K] [NumberField K] {j₀ : ℤ} {p : ℕ}
    {P : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K (6 * p : K) = 1) :
    w.valuation K (((weierstrass_curve_of_j_parameter j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  have eva_108 : P ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne (addOrderOf_zero (G := (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point) ▸ hP)
  have h_loc_5765 : p • P = 0 := by
    rw [← hP]
    exact addOrderOf_nsmul_eq_zero P
  have := Fact.mk hp
  obtain ⟨e, ⟨hinj, -⟩, -⟩ :=
    hB K (weierstrass_curve_of_j_parameter j₀ (0 : K)) p (special_j_discriminant_ne_zero hj) (by omega)
  set padic_matrix_set_transform := AlgebraicClosure K
  set S : Finset padic_matrix_set_transform := Finset.univ.biUnion fun v => affine_point_coordinates_1 (e v)
  set M := IntermediateField.adjoin K (S : Set padic_matrix_set_transform)
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := NumberField.of_module_finite K M
  have hlift : ∀ v, ∃ Q : ((weierstrass_curve_of_j_parameter j₀ (0 : K)).baseChange M).toAffine.Point,
      Affine.Point.map (W' := weierstrass_curve_of_j_parameter j₀ (0 : K)) M.val Q = e v := fun v =>
    frobenius_substitution_bound _ M (e v) fun z hz =>
      IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hz⟩)
  choose lift hlift using hlift
  have h_inj_89 := Affine.Point.map_injective (W' := weierstrass_curve_of_j_parameter j₀ (0 : K)) M.val
  have h_inj_179 : Function.Injective lift := fun a b h => hinj (by rw [← hlift a, ← hlift b, h])
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).image lift
  have hs : s.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ h_inj_179, Finset.card_univ]
    simp
  have h_mem_1929 : ∀ Q ∈ s, p • Q = 0 := by
    intro Q hQ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    apply h_inj_89
    rw [map_nsmul, hlift, ← map_nsmul, prime_nsmul_vector, map_zero, map_zero]
  obtain ⟨Q, h_loc_17785, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) w.asIdeal
  let w' : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, h_loc_17785.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hQ
  have com_102 : ∀ x : K, w.valuation K x ^ w.asIdeal.ramificationIdx' w'.asIdeal =
      w'.valuation M (algebraMap K M x) := HeightOneSpectrum.valuation_liesOver M w w'
  have he : w.asIdeal.ramificationIdx' w'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot
  have hw' : w'.valuation M (6 * p : M) = 1 := by
    have abv_100 := com_102 (6 * p)
    rw [hw, one_pow] at abv_100
    simpa [map_ofNat] using abv_100.symm
  set P' := Affine.Point.map (W' := weierstrass_curve_of_j_parameter j₀ (0 : K)) (Algebra.ofId K M)
    (show ((weierstrass_curve_of_j_parameter j₀ (0 : K)).baseChange K).toAffine.Point from P)
  have h_loc_17225 :=
    Affine.Point.map_injective (W' := weierstrass_curve_of_j_parameter j₀ (0 : K)) (F := K) (Algebra.ofId K M)
  have h_ne_zero_1206 : P' ≠ 0 := fun h => eva_108 (h_loc_17225 (h.trans (map_zero _).symm))
  have h_loc_4205 : p • P' = 0 := by
    rw [← map_nsmul]
    exact (congrArg _ h_loc_5765).trans (map_zero _)
  have hψ : ((weierstrass_curve_of_j_parameter j₀ (0 : K)).baseChange M).preΨ p =
      ((weierstrass_curve_of_j_parameter j₀ (0 : K)).preΨ p).map (algebraMap K M) := map_preΨ _ _ _
  have hsep := hS M w' j₀ p
  rw [← special_j_curve_base_change (R := K)] at hsep
  obtain ⟨-, h2, -⟩ := hsep (s := s) hj hp h5 hw' hs (by convert h_mem_1929) P' P'
    (by convert h_loc_4205) (by convert h_loc_4205) h_ne_zero_1206
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl eva_108
  have hx : P'.xRep 0 = algebraMap K M x := rfl
  rw [hx, hψ, derivative_map, eval_map, eval₂_at_apply, ← com_102] at h2
  exact root_eq_one_of_positive_order he h2

open Classical in
private theorem finite_place_condition_of_estimates (hB : torsion_basis_product_formula) (hR : odd_torsion_iff_pre_psi_vanishes)
    (hS : division_polynomial_and_torsion_unit_conditions) : elliptic_discriminant_condition_1 := by
  intro K _ _ j₀ p P hj hp h5 hP
  exact ⟨eval_of_nested_relation hB hR hj hp h5 hP,
    fun _ w hw _ => exceptional_invariant_torsion_bound hB hS hj hp h5 hP w hw⟩

open Classical in
theorem dedekind_weierstrass_bound : curve_valuation_condition :=
  fun hB hR hS => finite_place_condition_of_estimates hB hR hS

end Corollaries_1
