module
public import P.DerivationRankConditions_M67838
public import P.PolynomialSizeBoundsMono_M20204

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.number_field_polynomial_2.PolynomialSubstitution_25
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem val_eq_hom_of_mem {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by simp [FieldValuedPoint.val, hx]

private theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]; exact z.φ.map_zero

private theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]; exact z.φ.map_one

private theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (z.A.add_mem hx hy)]
  exact z.φ.map_add ⟨x, hx⟩ ⟨y, hy⟩

private theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (z.A.mul_mem hx hy)]
  exact z.φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩

private theorem val_int_cast (n : ℤ) : z.val (n : K) = n := by
  rw [val_eq_hom_of_mem z (intCast_mem z.A n), show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from
    Subtype.ext (by simp)]
  exact map_intCast z.φ n

private theorem place_val_linear_combination {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using place_val_zero z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      has_value_at_add z (hx i) (z.A.sum_mem fun j _ => hx j), ih]

private theorem map_inv_of_mem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [place_val_zero]
  have h := residue_congr_mul z hx hx'
  rw [mul_inv_cancel₀ h0, val_100] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem det_mem_and_map_1 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K)
    (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M' : Matrix κ κ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = z.A.subtype M'.det := by rw [RingHom.map_det]; rfl
  have h2 : z.φ.mapMatrix M' = M.map z.val := by
    ext i j; exact (val_eq_hom_of_mem z (hM i j)).symm
  refine ⟨h1 ▸ (M'.det).2, ?_⟩
  rw [val_eq_hom_of_mem z (h1 ▸ (M'.det).2), ← h2, ← RingHom.map_det]
  congr 1; exact Subtype.ext h1

private theorem finite_derivation_apply {ι : Type} [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ b ∈ s, D b) x = ∑ b ∈ s, D b x := by
  rw [show ⇑(∑ b ∈ s, D b) = ∑ b ∈ s, ⇑(D b) from map_sum Derivation.coeFnAddMonoidHom D s,
    Finset.sum_apply]
end Values

section CommonModulusApproximation_1
variable {σ : Type}

private theorem coefficient_height_eq_sum_of_support_subset_1 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    coefficient_height P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem coefficient_height_add_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := by
  classical
  rw [coefficient_height_eq_sum_of_support_subset_1 (MvPolynomial.support_add (p := P) (q := Q)),
    coefficient_height_eq_sum_of_support_subset_1 (Finset.subset_union_left (s₂ := Q.support)),
    coefficient_height_eq_sum_of_support_subset_1 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

private theorem coefficient_height_sum_le_2 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    coefficient_height (∑ i ∈ s, P i) ≤ ∑ i ∈ s, coefficient_height (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficient_height]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coefficient_height_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coefficient_height_monomial_le_1 (m : σ →₀ ℕ) (c : ℤ) : coefficient_height (monomial m c) ≤ c.natAbs := by
  classical
  rw [coefficient_height_eq_sum_of_support_subset_1 (MvPolynomial.support_monomial_subset (s := m) (a := c))]
  simp

private theorem quadratic_sum_field_condition {ι : Type} [Fintype ι] (p q : ι → σ) (c : ι → ℤ) {X N : ℕ}
    (hN : 2 ≤ N) (hc : ∑ i, (c i).natAbs ≤ X ^ N) :
    projective_point_field_condition X N (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (totalDegree_monomial_le _ _).trans ?_), ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simpa using hN
  · exact (coefficient_height_sum_le_2 _ _).trans ((Finset.sum_le_sum fun i _ => coefficient_height_monomial_le_1 _ _).trans hc)

private theorem aeval_quadratic_sum {K ι : Type} [CommRing K] [Fintype ι] (p q : ι → σ) (c : ι → ℤ)
    (y : σ → K) :
    aeval y (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) =
      ∑ i, (c i : K) * (y (p i) * y (q i)) := by
  simp [aeval_monomial, Finsupp.prod_add_index', pow_add]

private theorem twice_add_two_le_pow (n : ℕ) : n + n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega

private theorem double_le_size (n : ℕ) : n + n ≤ size n := by
  exact (twice_add_two_le_pow n).trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem sq_le_pow_size {a L X : ℕ} (ha : a ≤ L) (hX : 2 ≤ X) : a * a ≤ X ^ size L := by
  calc a * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ size L :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.add_le_add ha ha).trans (double_le_size L))
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _

private theorem genus_bound_four_lower_bound (a : ℕ) : submodule_dimension_bound_of_span a 3 + 3 * submodule_dimension_bound_of_span a 1 + 1 ≤ submodule_dimension_bound_of_span a 4 := by
  simp only [submodule_dimension_bound_of_span]
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h3 : 1000 * (a + 1) ≤ (1000 * (a + 1)) ^ 3 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h5 : (1000 * (a + 1)) ^ 3 * 1000 ≤ (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) :=
    Nat.mul_le_mul_left _ hc
  rw [pow_one, pow_succ _ 3]
  linarith
end CommonModulusApproximation_1

section Laws
variable {𝒢 : Germ ℚ}

private theorem arithmetic_scale_of_bound_le {a X L k L' k' : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L k) (ha : a ≤ L')
    (hle : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) : 𝒢.ArithmeticScaleConditions a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  refine ⟨hs, ha, hX, fun H h_ne_zero_173 hS => hH H h_ne_zero_173 ⟨hS.1.trans (polynomial_size_bounds_mono_2 hle), hS.2.trans ?_⟩⟩
  exact Nat.pow_le_pow_right (by omega) (polynomial_size_bounds_mono_2 hle)

private theorem weighted_polynomial_evaluation_bound (h_loc_8440 : absolute_value_integral_condition) {a X L : ℕ} {ι : Type} [Fintype ι] {y : ι → 𝒢.K}
    {P : MvPolynomial ι ℤ} (hr : 𝒢.ArithmeticScaleConditions a X L 0) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, 𝒢.EquivariantDomainMap X L (y l))
    (hP : projective_point_field_condition X (size L) P) : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (aeval y P) :=
  (h_loc_8440 ℚ 𝒢 a X L).2.2.2.1 ι y P hr.1 hr.2.1 hr.2.2.1 hι hy hP

private theorem equivariant_domain_inv (h_loc_8440 : absolute_value_integral_condition) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.ArithmeticScaleConditions a X L 0)
    (hf : 𝒢.EquivariantDomainMap X L f) :
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) f⁻¹ :=
  equivariant_domain_map_mono_1 (by have := hr.2.2.1; omega) le_rfl (by have := one_le_one_add_log_discr_1 a 1; omega)
    ((h_loc_8440 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).2

private theorem specialization_bound_of_alg_size (h_loc_8440 : absolute_value_integral_condition) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.ArithmeticScaleConditions a X L 0)
    (hf : 𝒢.EquivariantDomainMap X L f) (h0 : f ≠ 0) : 𝒢.z.val f ≠ 0 :=
  ((h_loc_8440 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).1 h0
end Laws

private theorem log_height_normalized_sum_le {κ : Type} [Fintype κ] (y : κ → ℚ) (R : ℕ) (l : κ) (e : κ → ℤ)
    (he : ∀ i, |e i| ≤ R) (eva_108 : ∑ i, (e i : ℚ) * (y i / y l) ≠ 0) :
    logHeight₁ (∑ i, (e i : ℚ) * (y i / y l)) ≤ logHeight y + card κ * R := by
  classical
  have hR : 1 ≤ R := by
    by_contra h
    refine eva_108 (Finset.sum_eq_zero fun i _ => ?_)
    have := he i
    have : e i = 0 := abs_nonpos_iff.mp (by omega)
    simp [this]
  have hsum : ∑ i, (e i : ℚ) * (y i / y l) = (∑ i, (e i : ℚ) * y i) / y l := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  let A : Fin 2 × κ → ℤ := fun p => if p.1 = 0 then e p.2 else if p.2 = l then 1 else 0
  have weierstrass_root_parameters : ![∑ i, (e i : ℚ) * y i, y l] = fun j => ∑ i, ((Int.cast ∘ A) (j, i) : ℚ) * y i := by
    funext j; fin_cases j <;> simp [A]
  have hA1 : A (1, l) = 1 := by simp [A]
  have hgcd : Finset.univ.gcd A = 1 :=
    Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
      (hA1 ▸ Finset.gcd_dvd (Finset.mem_univ _))
  have : Nonempty κ := ⟨l⟩
  have hsup : (⨆ p, |A p|) ≤ R := ciSup_le fun p => by
    simp only [A]; split_ifs
    · exact he _
    · rw [abs_one]; exact_mod_cast hR
    · simp
  have h_loc_4243 : 1 ≤ ⨆ p, |A p| := by
    have := le_ciSup (Set.finite_range fun p => |A p|).bddAbove (1, l)
    simpa [hA1] using this
  have hκ : 1 ≤ card κ := Fintype.card_pos
  have h_le_7367 : logHeight (Int.cast ∘ A : Fin 2 × κ → ℚ) ≤ Real.log R := by
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    exact Real.log_le_log (by exact_mod_cast (by omega : (0 : ℤ) < ⨆ p, |A p|))
      (by exact_mod_cast hsup)
  rw [hsum, logHeight₁_div_eq_logHeight, weierstrass_root_parameters]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < card κ * R := by positivity
  have exh_100 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (by positivity) (by positivity)] at exh_100
  push_cast
  linarith

section Frame
variable {𝒢 : Germ ℚ} {a X L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → 𝒢.K}
  {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {g : κ → 𝒢.K}

private theorem card_le_of_minor_det_ne_zero {I : κ → ι}
    (hI : (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I).det ≠ 0) :
    card κ ≤ card ι := by
  refine Fintype.card_le_of_injective I fun i j hij => ?_
  by_contra eva_108
  exact hI (det_zero_of_column_eq eva_108 fun k => by simp [jacobian_minor, hij])

private theorem exists_factorial_coordinates (h_loc_8440 : absolute_value_integral_condition) (hDF : exists_diagonal_derivations) (hr : 𝒢.ArithmeticScaleConditions a X L 4)
    (hf : 𝒢.ScaleSeparationBounds a X L f) (wed_100 : 𝒢.IndependentTriple X L v) (hg : ∀ i, 𝒢.EquivariantDomainMap X L (g i)) (I : κ → ι)
    (hI : (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I).det ≠ 0) :
    ∃ γ : κ → 𝒢.K, (∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1) (γ i)) ∧
      𝒢.z.val ∘ γ = (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
      ∀ i, reflected_polynomial_derivation_bound (f ∘ I) γ (v i) = g i := by
  have hX : 2 ≤ X := hr.2.2.1
  have hκ : card κ ≤ a := (card_le_of_minor_det_ne_zero hI).trans hf.1
  have hmem : ∀ l, f l ∈ 𝒢.z.A := fun l => (hf.2 l).1.1
  have h_loc_11548 : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.isLocal _ (hmem l) (hf.2 l).2
  have eva_108 : ∀ l, f l ≠ 0 := fun l h0 => (hf.2 l).2 (by rw [h0]; exact place_val_zero _)
  have rea_104 : 𝒢.ArithmeticScaleConditions a X L 2 :=
    arithmetic_scale_of_bound_le hr hr.2.1 (by have := genus_bound_mono a (by norm_num : 2 ≤ 4); omega)
  have hvf : ∀ b l, v b (f l) ∈ 𝒢.z.A := fun b l =>
    ((h_loc_8440 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v b) rea_104 (hf.2 l).1 fun i => wed_100.2 b i).1
  let M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (f (I k)) / f (I k)
  have h_mem_905 : ∀ b k, M b k ∈ 𝒢.z.A := fun b k => by
    simp only [M, Matrix.of_apply, div_eq_mul_inv]; exact 𝒢.z.A.mul_mem (hvf b _) (h_loc_11548 _)
  have h_loc_14559 : M.map 𝒢.z.val = jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I := by
    ext b k
    simp only [M, Matrix.map_apply, Matrix.of_apply, jacobian_minor, Germ.exists_complementary_rank_minor, Function.comp_apply,
      div_eq_mul_inv]
    rw [residue_congr_mul _ (hvf b _) (h_loc_11548 _), map_inv_of_mem _ (hmem _) (h_loc_11548 _)]
  have blo_104 : der_108 v (f ∘ I) ≠ 0 := by
    intro h0
    have h := (det_mem_and_map_1 𝒢.z M h_mem_905).2
    rw [show M.det = der_108 v (f ∘ I) from rfl, h0, place_val_zero, h_loc_14559] at h
    exact hI h.symm
  obtain ⟨P, hP⟩ := hDF ℚ 𝒢 a X L κ (f ∘ I) v
    (arithmetic_scale_of_bound_le hr hr.2.1 (by have := genus_bound_mono a (by norm_num : 3 ≤ 4); omega))
    ⟨hκ, fun i => hf.2 (I i)⟩ wed_100 blo_104
  obtain ⟨h_arg_3951, h_loc_2047, -, -, h_loc_16134, -⟩ := hP
  have h_loc_14038 : P * M = 1 := by
    ext i k
    have h := h_loc_16134 i k
    simp only [Function.comp_apply, finite_derivation_apply, Derivation.smul_apply, smul_eq_mul] at h
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [eva_108]
  have h_le_3861 : M * P = 1 := mul_eq_one_comm.mp h_loc_14038
  refine ⟨P *ᵥ g, fun i => ?_, ?_, fun j => ?_⟩
  · have hc : card (κ ⊕ κ) ≤ 2 ^ a := by
      rw [Fintype.card_sum]; exact (Nat.add_le_add hκ hκ).trans (twice_add_two_le_pow a)
    have hL : L ≤ L + submodule_dimension_bound_of_span a 3 := Nat.le_add_right _ _
    have h := weighted_polynomial_evaluation_bound h_loc_8440 (ι := κ ⊕ κ) (y := Sum.elim (P i) g)
      (P := ∑ b, monomial (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr b) 1) (1 : ℤ))
      (arithmetic_scale_of_bound_le hr (hr.2.1.trans hL) (by have := genus_bound_four_lower_bound a; rw [genus_bound_zero]; omega)) hc
      (fun o => by
        cases o with
        | inl b => exact h_arg_3951 i b
        | inr b => exact equivariant_domain_map_mono_1 (by omega) le_rfl hL (hg b))
      (quadratic_sum_field_condition _ _ _ (two_le_twice_floor_exp_add_one _) ?_)
    · rw [aeval_quadratic_sum] at h
      simpa [Matrix.mulVec, dotProduct] using h
    · simpa using hκ.trans ((Nat.le_mul_self a).trans (sq_le_pow_size (hr.2.1.trans hL) hX))
  · funext i
    have h_loc_9876 : P.map 𝒢.z.val = (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I)⁻¹ := h_loc_2047
    rw [← h_loc_9876]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [place_val_linear_combination _ _ _ fun b => 𝒢.z.A.mul_mem (h_arg_3951 i b).1 (hg b).1]
    exact Finset.sum_congr rfl fun b _ => residue_congr_mul _ (h_arg_3951 i b).1 (hg b).1
  · have h := congrFun (show M *ᵥ (P *ᵥ g) = g by rw [mulVec_mulVec, h_le_3861, one_mulVec]) j
    simpa [reflected_polynomial_derivation_bound, M, Matrix.mulVec, dotProduct, mul_comm] using h

omit [DecidableEq κ] in
private theorem log_height_of_nonzero_linear_combination (h_loc_8440 : absolute_value_integral_condition) {R : ℕ} (hr : 𝒢.ArithmeticScaleConditions a X L 4) (hκ : card κ ≤ a)
    (hR : R ≤ a) {γ : κ → 𝒢.K} (hγ : ∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1) (γ i)) (l : κ)
    (e : κ → ℤ) (he : ∀ i, |e i| ≤ R)
    (eva_108 : ∑ i, (e i : 𝒢.K) * (γ i / γ l) ≠ 0) :
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 4) (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ≠ 0 ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) =
        ∑ i, (e i : ℚ) * (𝒢.z.val (γ i) / 𝒢.z.val (γ l)) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hc := genus_bound_four_lower_bound a
  have h1 := one_le_one_add_log_discr_1 a 1
  set L₂ := L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1
  have ha : a ≤ L₂ := hr.2.1.trans (by omega)
  have hinv := equivariant_domain_inv h_loc_8440 (arithmetic_scale_of_bound_le hr ha (by rw [genus_bound_zero]; omega)) (hγ l)
  have hy : ∀ o : Option κ, 𝒢.EquivariantDomainMap X (L₂ + submodule_dimension_bound_of_span a 1) (o.elim (γ l)⁻¹ γ) := fun o => by
    cases o with
    | none => exact hinv
    | some i => exact equivariant_domain_map_mono_1 (by omega) le_rfl (Nat.le_add_right _ _) (hγ i)
  have hs : projective_point_field_condition X (size (L₂ + submodule_dimension_bound_of_span a 1))
      (∑ i, monomial (Finsupp.single (some i) 1 + Finsupp.single none 1) (e i)) := by
    refine quadratic_sum_field_condition _ _ _ (two_le_twice_floor_exp_add_one _) ?_
    refine le_trans ?_ (sq_le_pow_size (ha.trans (Nat.le_add_right _ _)) hX)
    calc ∑ i, (e i).natAbs ≤ ∑ _i : κ, R := Finset.sum_le_sum fun i _ => by
            have := he i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      _ = card κ * R := by simp
      _ ≤ a * a := Nat.mul_le_mul hκ hR
  have hreg := weighted_polynomial_evaluation_bound h_loc_8440
    (arithmetic_scale_of_bound_le hr (ha.trans (Nat.le_add_right _ _)) (by rw [genus_bound_zero]; omega))
    (by rw [Fintype.card_option]; exact Nat.lt_two_pow_self.trans_le' (by omega)) hy hs
  rw [aeval_quadratic_sum] at hreg
  simp only [Option.elim] at hreg
  have heq : ∑ i, (e i : 𝒢.K) * (γ i * (γ l)⁻¹) = ∑ i, (e i : 𝒢.K) * (γ i / γ l) := by
    simp [div_eq_mul_inv]
  rw [heq] at hreg
  refine ⟨equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) hreg,
    specialization_bound_of_alg_size h_loc_8440 (arithmetic_scale_of_bound_le hr (ha.trans (by omega)) (by rw [genus_bound_zero]; omega)) hreg eva_108, ?_⟩
  have hm : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1
  simp only [div_eq_mul_inv]
  rw [place_val_linear_combination _ _ _ fun i => 𝒢.z.A.mul_mem (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_congr_mul _ (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1), val_int_cast,
    residue_congr_mul _ (hm i) hinv.1, map_inv_of_mem _ (hm l) hinv.1]
end Frame

theorem linear_independence_at_prime_1 : prime_linear_independence_condition_1 := by
  intro h_loc_8440 hDF 𝒢 a X L R h ι κ _ _ _ f v g x V hr hR hf wed_100 hg hH
  classical
  have key : ∀ I : κ → ι, (jacobian_minor x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
      (∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 1) (γ i)) ∧
        𝒢.z.val ∘ γ = (jacobian_minor x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
        ∀ i, reflected_polynomial_derivation_bound (f ∘ I) γ (v i) = g i :=
    fun I hI => exists_factorial_coordinates h_loc_8440 hDF hr hf wed_100 hg I hI
  let Γ : (κ → ι) → κ → 𝒢.K := fun I =>
    if hI : (jacobian_minor x V I).det ≠ 0 then (key I hI).choose else 0
  have hΓ : ∀ I (hI : (jacobian_minor x V I).det ≠ 0), Γ I = (key I hI).choose := fun I hI => by
    simp [Γ, hI]
  let E := Finset.Icc (-(R : ℤ)) R
  let scaled_ratio_mem_valuation_subring : (κ → ι) × κ × (κ → E) → 𝒢.K := fun t =>
    ∑ i, (((t.2.2 i : ℤ)) : 𝒢.K) * (Γ t.1 i / Γ t.1 t.2.1)
  let T := {t : (κ → ι) × κ × (κ → E) // (jacobian_minor x V t.1).det ≠ 0 ∧ scaled_ratio_mem_valuation_subring t ≠ 0}
  have hX : 2 ≤ X := hr.2.2.1
  have hE : ∀ (t : (κ → ι) × κ × (κ → E)) i, |((t.2.2 i : ℤ))| ≤ R := fun t i =>
    abs_le.mpr (Finset.mem_Icc.mp (t.2.2 i).2)
  have hnew : ∀ t : T, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 4) (scaled_ratio_mem_valuation_subring t.1) ∧ 𝒢.z.val (scaled_ratio_mem_valuation_subring t.1) ≠ 0 ∧
      logHeight₁ (𝒢.z.val (scaled_ratio_mem_valuation_subring t.1)) ≤ h + card κ * R := by
    intro ⟨⟨I, l, e⟩, hI, eva_108⟩
    have hs := (key I hI).choose_spec
    have hκ : card κ ≤ a := (card_le_of_minor_det_ne_zero hI).trans hf.1
    simp only [scaled_ratio_mem_valuation_subring, hΓ I hI] at eva_108 ⊢
    obtain ⟨hreg, com_102, complex_function_pairing⟩ :=
      log_height_of_nonzero_linear_combination h_loc_8440 hr hκ hR hs.1 l (fun i => e i) (fun i => hE (I, l, e) i) eva_108
    refine ⟨hreg, com_102, ?_⟩
    rw [complex_function_pairing] at com_102 ⊢
    have hy : 𝒢.z.val ∘ (key I hI).choose = _ := hs.2.1
    refine (log_height_normalized_sum_le (𝒢.z.val ∘ (key I hI).choose) R l (fun i => e i)
      (fun i => hE (I, l, e) i) com_102).trans ?_
    rw [hy]
    linarith [hH I hI]
  refine ⟨card T, fun k => scaled_ratio_mem_valuation_subring ((Fintype.equivFin T).symm k).1, ⟨?_, fun k => ?_⟩, fun k => ?_,
    fun I hI => ?_⟩
  · rw [Fintype.card_fin]
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, E, Int.card_Icc]
    rw [show (R + 1 - -R : ℤ).toNat = 2 * R + 1 by omega, mul_pow]
    ring
  · exact ⟨(hnew _).1, (hnew _).2.1⟩
  · exact (hnew _).2.2
  · have hs := (key I hI).choose_spec
    refine ⟨(key I hI).choose, fun i => equivariant_domain_map_mono_1 (by omega) le_rfl ?_ (hs.1 i), hs.2.1, hs.2.2, ?_⟩
    · have := genus_bound_four_lower_bound a; omega
    intro l e he
    by_cases hz : ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) = 0
    · exact Or.inl hz
    right
    let e' : κ → E := fun i => ⟨e i, Finset.mem_Icc.mpr (abs_le.mp (he i))⟩
    have hc : scaled_ratio_mem_valuation_subring (I, l, e') = ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) := by
      simp [scaled_ratio_mem_valuation_subring, e', hΓ I hI]
    refine ⟨Fintype.equivFin T ⟨(I, l, e'), hI, hc ▸ hz⟩, ?_⟩
    simp [hc]

end w_arith.V.number_field_polynomial_2
