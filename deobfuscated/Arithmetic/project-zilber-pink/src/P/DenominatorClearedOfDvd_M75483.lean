import Mathlib
import P.EquivariantDomainMap_M96860

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix IsHypersurfacePresentation
open Top (BoundedLieFiltration)
open multivariate_polynomial_analytic_hypothesis (Pad_200)
open RankedValueSpace (root_coordinate_condition_2 root_datum_compatible)


theorem linear_independent_rat_cast_complex {n : ℕ} {ι : Type} (v : ι → complex_coordinate_condition n ℚ) (wed_100 : LinearIndependent ℚ v) :
    LinearIndependent ℂ (fun i => fun k => ((v i k : ℚ) : ℂ)) := by
  rw [linearIndependent_iff'] at wed_100 ⊢
  intro s g hg i hi
  by_contra eva_108
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ (g i) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact eva_108 ((Module.forall_dual_apply_eq_zero_iff ℚ (g i)).1 h)
  refine hφ (wed_100 s (fun j => φ (g j)) ?_ i hi)
  funext k
  have hk := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  have h2 := congrArg φ hk
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (g j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem finrank_eigenspace_le_1 {n : ℕ} (A : transform_compatible n ℂ) (S : Finset ℂ) :
    ∑ b ∈ S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b) ≤ n := by
  classical
  have hind : iSupIndep fun b : S => Module.End.eigenspace (Matrix.toLin' A) (b : ℂ) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A)).comp Subtype.val_injective
  have hinj := hind.dfinsupp_lsum_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have e : Module.finrank ℂ (Π₀ b : S, (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))) =
      ∑ b : S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ)) :=
    Module.finrank_directSum ℂ fun b : S => (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))
  rw [e, Finset.sum_coe_sort S (fun b => Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b))] at hle
  exact hle

theorem exists_complex_eigenvector {n : ℕ} (δ : transform_compatible n ℚ) {b : ℂ} (hb : b ∈ (minpoly ℚ δ).rootSet ℂ) :
    ∃ z : complex_coordinate_condition n ℂ, z ≠ 0 ∧ δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z := by
  have scaled_root_bound : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).IsRoot b := by
    rw [Polynomial.mem_rootSet] at hb
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hb.2
  obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
  have hc : (δ.map (Rat.castHom ℂ)).charpoly.IsRoot b := by
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
    rw [show algebraMap ℚ ℂ = Rat.castHom ℂ from rfl] at scaled_root_bound
    rw [scaled_root_bound.eq_zero, zero_mul]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
  obtain ⟨z, h_loc_8439, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  refine ⟨z, h_loc_8439, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hz
  have hs : (Matrix.scalar (Fin n) b) *ᵥ z = b • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [hs] at hz
  exact hz.symm

theorem eigenvalue_mem_minpoly_root_set {n : ℕ} (δ : transform_compatible n ℚ) {b : ℂ} {z : complex_coordinate_condition n ℂ} (h_loc_8439 : z ≠ 0)
    (hz : δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z) : b ∈ (minpoly ℚ δ).rootSet ℂ := by
  have ten_101 : ∀ k : ℕ, (δ.map (Rat.cast : ℚ → ℂ)) ^ k *ᵥ z = b ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz, smul_smul, pow_succ]
  have exi_115 : ∀ P : Polynomial ℚ, (Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) P) *ᵥ z = (Polynomial.aeval b P) • z := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, Matrix.add_mulVec, hP, hQ, add_smul]
    | monomial k r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec, ten_101, Matrix.mulVec_smul]
      rw [show (algebraMap ℚ (transform_compatible n ℂ)) r = (r : ℂ) • (1 : transform_compatible n ℂ) by
        rw [Algebra.algebraMap_eq_smul_one]; rw [← Rat.cast_smul_eq_qsmul ℂ]]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      simp [mul_comm]
  have hA : Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) (minpoly ℚ δ) = 0 := by
    have := minpoly.aeval ℚ δ
    have h2 := congrArg (Rat.castHom ℂ).mapMatrix this
    rw [map_zero] at h2
    rw [← h2]
    exact (Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId ℚ ℂ)) δ (minpoly ℚ δ)).trans rfl
  have := exi_115 (minpoly ℚ δ)
  rw [hA, Matrix.zero_mulVec] at this
  have h0 : Polynomial.aeval b (minpoly ℚ δ) = 0 := by
    by_contra h
    exact h_loc_8439 (by simpa [h] using this.symm)
  exact (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Matrix.isIntegral δ), h0⟩

theorem rat_cast_mul_vec_1 {n : ℕ} (δ : transform_compatible n ℚ) (v : complex_coordinate_condition n ℚ) :
    δ.map (Rat.cast : ℚ → ℂ) *ᵥ (fun k => ((v k : ℚ) : ℂ)) = fun k => (((δ *ᵥ v) k : ℚ) : ℂ) := by
  ext k; simp [Matrix.mulVec, dotProduct]

theorem eigenspace_separation_of_separable {n : ℕ} (δ : transform_compatible n ℚ) (𝔱 : RootCorootAxioms n) (h1 : ∀ a ∈ 𝔱, δ *ᵥ a = a) (hsep : (minpoly ℚ δ).Separable)
    (exists_weighted_homogeneous_monic_relation : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱) :
    (∀ b : ℂ, b ≠ 1 → ∀ z z' : complex_coordinate_condition n ℂ, z ≠ 0 → δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z →
      δ.map (Rat.cast : ℚ → ℂ) *ᵥ z' = b • z' → ∃ c : ℂ, z' = c • z) ∧
    (∀ z : complex_coordinate_condition n ℂ, δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = z →
      z ∈ Submodule.span ℂ ((fun a : complex_coordinate_condition n ℚ => fun k => ((a k : ℚ) : ℂ)) '' (𝔱 : Set (complex_coordinate_condition n ℚ)))) := by
  classical
  set A := δ.map (Rat.cast : ℚ → ℂ) with hA
  set E : ℂ → Submodule ℂ (complex_coordinate_condition n ℂ) := fun b => Module.End.eigenspace (Matrix.toLin' A) b with hE
  have mem_gen_eigenspace_iff : ∀ b z, z ∈ E b ↔ A *ᵥ z = b • z := fun b z => by
    simp [E, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  set R := ((minpoly ℚ δ).rootSet ℂ).toFinset with h_loc_13445
  have hR : R.card = (minpoly ℚ δ).natDegree := by
    rw [Set.toFinset_card]; exact Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hpos : ∀ b ∈ R, 1 ≤ Module.finrank ℂ (E b) := fun b hb => by
    obtain ⟨z, h_loc_8439, hz⟩ := exists_complex_eigenvector δ (Set.mem_toFinset.1 hb)
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨z, (mem_gen_eigenspace_iff b z).2 hz⟩, by simpa using h_loc_8439⟩
  have has_independent_restrictions : ∀ s ⊆ R, s.card ≤ ∑ b ∈ s, Module.finrank ℂ (E b) := fun s hs => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun b hb => hpos b (hs hb)
  set w := fun i : Fin (Module.finrank ℚ 𝔱) => fun k => ((((Module.finBasis ℚ 𝔱 i : 𝔱) : complex_coordinate_condition n ℚ) k : ℚ) : ℂ) with hw
  have hwi : LinearIndependent ℂ w :=
    linear_independent_rat_cast_complex _ ((Module.finBasis ℚ 𝔱).linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype 𝔱))
  set GermExpressionBound := Submodule.span ℂ (Set.range w) with h_arg_5361
  have hSp : Module.finrank ℂ GermExpressionBound = Module.finrank ℚ 𝔱 := by rw [finrank_span_eq_card hwi, Fintype.card_fin]
  have h_le_3070 : GermExpressionBound ≤ E 1 := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_gen_eigenspace_iff, one_smul, hw]
    simp only
    rw [rat_cast_mul_vec_1, h1 _ (Module.finBasis ℚ 𝔱 i).2])
  have h_loc_18314 : Module.finrank ℂ (E 1) + ∑ b ∈ R.erase 1, Module.finrank ℂ (E b) ≤ n := by
    have := finrank_eigenspace_le_1 A (insert 1 (R.erase 1))
    rw [Finset.sum_insert (Finset.notMem_erase 1 R)] at this
    exact this
  have hcard : (minpoly ℚ δ).natDegree - 1 ≤ (R.erase 1).card := by
    have := Finset.pred_card_le_card_erase (s := R) (a := 1); omega
  have h_loc_6199 := has_independent_restrictions (R.erase 1) (Finset.erase_subset 1 R)
  have h_le_1801 : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (E 1) := hSp ▸ Submodule.finrank_mono h_le_3070
  constructor
  · intro b hb z z' h_loc_8439 hz hz'
    have h_mem_1178 : b ∈ R.erase 1 := Finset.mem_erase.2 ⟨hb, Set.mem_toFinset.2 (eigenvalue_mem_minpoly_root_set δ h_loc_8439 hz)⟩
    have h_le_3549 : Module.finrank ℂ (E b) ≤ 1 := by
      by_contra hlt
      have h2 : 2 ≤ Module.finrank ℂ (E b) := by omega
      have h3 := has_independent_restrictions ((R.erase 1).erase b) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have h4 := Finset.add_sum_erase (R.erase 1) (fun c => Module.finrank ℂ (E c)) h_mem_1178
      have h5 := Finset.card_erase_add_one h_mem_1178
      omega
    have h_loc_21736 : Module.finrank ℂ (E b) = 1 := le_antisymm h_le_3549 (hpos b (Finset.mem_of_mem_erase h_mem_1178))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z, (mem_gen_eigenspace_iff b z).2 hz⟩ : E b) (by simpa using h_loc_8439)).1 h_loc_21736
      ⟨z', (mem_gen_eigenspace_iff b z').2 hz'⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this.symm
  · intro z hz
    have number_field_polynomial_4 : Module.finrank ℂ (E 1) ≤ Module.finrank ℚ 𝔱 := by omega
    have heq : GermExpressionBound = E 1 := Submodule.eq_of_le_of_finrank_le h_le_3070 (by rw [hSp]; exact number_field_polynomial_4)
    have coordinate_height_bound_one : z ∈ E 1 := (mem_gen_eigenspace_iff 1 z).2 (by rw [one_smul]; exact hz)
    rw [← heq] at coordinate_height_bound_one
    refine Submodule.span_mono ?_ coordinate_height_bound_one
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Module.finBasis ℚ 𝔱 i).2, rfl⟩

theorem ad_add_and_smul {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R] (x y : complex_coordinate_condition n R) (r : R) :
    ad L R (x + y) = ad L R x + ad L R y ∧ ad L R (r • x) = r • ad L R x := by
  constructor
  · simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem rat_cast_ad_mul_vec {n : ℕ} (L : IntegralLieBracket n) (b a : complex_coordinate_condition n ℚ) :
    ad L ℝ (cartier_operator_of_perfect_field b) *ᵥ cartier_operator_of_perfect_field a = cartier_operator_of_perfect_field (ad L ℚ b *ᵥ a) := by
  ext i
  simp only [cartier_operator_of_perfect_field, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem ad_residue_eq_zero {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (hm : root_coordinate_condition_2 D 𝔱 x) {z : complex_coordinate_condition D.n ℝ} (hz : z ∈ derivation_residue_set 𝔱) :
    ad D.L ℝ x *ᵥ z = 0 := by
  have hx := hm.1.2.2
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℝ (cartier_operator_of_perfect_field b) *ᵥ cartier_operator_of_perfect_field a = 0 := fun a ha b hb => by
    rw [rat_cast_ad_mul_vec, (hm.2 a).1 ha b hb]; ext; simp [cartier_operator_of_perfect_field]
  have valuation_comparison_of_relations : ∀ a ∈ 𝔱, ∀ y ∈ derivation_residue_set 𝔱, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0 := fun a ha y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, hb, rfl⟩ := hy; exact base a ha b hb
    | zero => simp [ad]
    | add y y' _ _ h h' => rw [(ad_add_and_smul D.L ℝ y y' 1).1, Matrix.add_mulVec, h, h', add_zero]
    | smul r y _ h => rw [(ad_add_and_smul D.L ℝ y y r).2, Matrix.smul_mulVec, h, smul_zero]
  have rational_function_derivation_identity : ∀ a ∈ 𝔱, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field a = 0 := fun a ha => valuation_comparison_of_relations a ha x hx
  clear hm
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact rational_function_derivation_identity a ha
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
  | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]

theorem sd_eq_zero_of_root_coordinate {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (hm : root_coordinate_condition_2 D 𝔱 x) : D.sd x = 0 := by
  have hx := hm.1
  have hle : D.subobject_of_weighted_submodule x ≤ 𝔱 := sInf_le ⟨hx.2.1, hx.2.2⟩
  have hrs : derivation_residue_set (D.subobject_of_weighted_submodule x) ≤ derivation_residue_set 𝔱 := Submodule.span_mono (Set.image_mono hle)
  have h_mem_1423 : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hx.1
  have hbot : derivation_residue_set (D.subobject_of_weighted_submodule x) ⊓ D.pp x = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨coordinate_height_bound_one, hz2⟩
    obtain ⟨w, rfl⟩ := hz2
    have h0 : ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w) = 0 := ad_residue_eq_zero hm (hrs coordinate_height_bound_one)
    have e : (ad D.L ℝ x).mulVecLin w = -((ad D.L ℝ x) *ᵥ (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w))) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, h_mem_1423.1,
        Matrix.neg_mulVec, neg_neg]
    rw [Submodule.mem_bot, e, h0, Matrix.mulVec_zero, neg_zero]
  unfold IsHypersurfacePresentation.sd IsHypersurfacePresentation.dyadic_quadratic_valuation_bound
  rw [hbot, finrank_bot, Nat.zero_div]

theorem fixed_of_fixed_on_subspace {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (hm : root_coordinate_condition_2 D 𝔱 x) {δ : transform_compatible D.n ℚ} (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ x = x := by
  have hx := hm.1.2.2
  show δ.map (Rat.cast : ℚ → ℝ) *ᵥ x = x
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have e : δ.map (Rat.cast : ℚ → ℝ) *ᵥ cartier_operator_of_perfect_field a = cartier_operator_of_perfect_field (δ *ᵥ a) := by ext i; simp [cartier_operator_of_perfect_field, Matrix.mulVec, dotProduct]
    rw [e, hδ a ha]
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h']
  | smul r y _ h => rw [Matrix.mulVec_smul, h]


theorem abs_le_one_of_integral_1 {ν : AbsoluteValue ℂ ℝ} (nonarchimedean_sum_le_one_mul : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => nonarchimedean_sum_le_one_mul.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have h_loc_23187 : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [h_loc_23187] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h_loc_23187, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := nonarchimedean_sum_le_one_mul.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem padic_abs_nat_of_not_dvd {p : ℕ} (v : Pad_200 p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.nonarchimedean_sum_le_one_mul.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have h_le_8158 : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.nonarchimedean_sum_le_one_mul ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm h_le_8158 ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem exists_nat_mul_integral {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this


open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)

theorem frobenius_fixes_of_one {p : ℕ} {v : Pad_200 p} {k : BoundedLieFiltration} (h : One v k) : ∀ a ∈ k, v.σ a = a := by
  intro a ha
  have hle : ∀ ε : ℝ, 0 < ε → v.ν (v.σ a - a) < ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := h.2 a ha ε hε
    have e1 : v.σ a - a = v.σ (a - q) + -(a - q) := by rw [map_sub, map_ratCast]; ring
    rw [e1]
    calc v.ν (v.σ (a - q) + -(a - q)) ≤ max (v.ν (v.σ (a - q))) (v.ν (-(a - q))) := v.nonarchimedean_sum_le_one_mul _ _
      _ < ε := by rw [(v.fr _).1, map_neg_eq_map, max_self]; exact hq
  have h0 : v.ν (v.σ a - a) = 0 := by
    by_contra eva_108
    exact lt_irrefl _ (hle _ (lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm eva_108)))
  exact sub_eq_zero.1 (v.ν.eq_zero.1 h0)

theorem denominator_cleared_of_dvd (r : ℚ) {d : ℕ} (h : r.den ∣ d) : ((d : ℚ) * r).den = 1 := by
  obtain ⟨t, rfl⟩ := h
  have e : ((r.den * t : ℕ) : ℚ) * r = ((t * r.num : ℤ) : ℚ) := by
    push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [e]; exact Rat.den_intCast _

theorem complexify_mul_vec_5 {n : ℕ} (A : transform_compatible n ℝ) (v : complex_coordinate_condition n ℝ) :
    A.map (fun r : ℝ => (r : ℂ)) *ᵥ block_mem_lie_algebra_iff v = block_mem_lie_algebra_iff (A *ᵥ v) := by
  ext i; simp [block_mem_lie_algebra_iff, Matrix.mulVec, dotProduct]

theorem ad_complex_of_real {n : ℕ} (L : IntegralLieBracket n) (x : complex_coordinate_condition n ℝ) :
    ad L ℂ (block_mem_lie_algebra_iff x) = (ad L ℝ x).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [ad, block_mem_lie_algebra_iff, Matrix.sum_apply]

theorem ad_rat_cast_real {n : ℕ} (L : IntegralLieBracket n) (a : complex_coordinate_condition n ℚ) :
    ad L ℝ (cartier_operator_of_perfect_field a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, cartier_operator_of_perfect_field, Matrix.sum_apply]

theorem rat_cast_matrix_via_real {n : ℕ} (δ : transform_compatible n ℚ) :
    integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ = (δ.map (Rat.cast : ℚ → ℝ)).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses]

theorem invariant_under_mul_vec {n : ℕ} (B : transform_compatible n ℤ) (v : complex_coordinate_condition n ℤ) : pairing_condition_of_abs_det_le B *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (B *ᵥ v) := by
  ext i; simp [pairing_condition_of_abs_det_le, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.mulVec, dotProduct]

theorem map_mul_ad_eq_of_fixed {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (hm : root_coordinate_condition_2 D 𝔱 x) {δ : transform_compatible D.n ℚ}
    (hH : ∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    δ.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (Rat.cast : ℚ → ℝ) := by
  have hx := hm.1.2.2
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (hH a)
    rw [map_mul, map_mul, hδ a ha] at h2
    rw [ad_rat_cast_real]; exact h2
  | zero => simp [ad]
  | add y y' _ _ h h' => rw [(ad_add_and_smul D.L ℝ y y' 1).1, Matrix.mul_add, Matrix.add_mul, h, h']
  | smul r y _ h => rw [(ad_add_and_smul D.L ℝ y y r).2, Matrix.mul_smul, Matrix.smul_mul, h]

theorem ad_eigenvalue_of_block_weight {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (hm : root_coordinate_condition_2 D 𝔱 x) {δ₀ : transform_compatible D.n ℚ} (hs : FilteredValuationUnit D 𝔱 δ₀) :
    ∃ wt : ℂ → ℤ, ∀ z b, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff x) *ᵥ z = (wt b : ℂ) • z := by
  classical
  obtain ⟨⟨h_loc_18302, -, hfix⟩, -, hsep, exists_weighted_homogeneous_monic_relation⟩ := hs
  have hL := eigenspace_separation_of_separable δ₀ 𝔱 hfix hsep exists_weighted_homogeneous_monic_relation
  have hI : ∀ z, ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff x) *ᵥ z = Complex.I • (ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ z) := fun z => by
    rw [(ad_add_and_smul D.L ℂ (block_mem_lie_algebra_iff x) (block_mem_lie_algebra_iff x) Complex.I).2, Matrix.smul_mulVec]
  have hcomm : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ * ad D.L ℂ (block_mem_lie_algebra_iff x) = ad D.L ℂ (block_mem_lie_algebra_iff x) * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ := by
    have h2 := congrArg Complex.ofRealHom.mapMatrix (map_mul_ad_eq_of_fixed hm h_loc_18302.1 hfix)
    rw [map_mul, map_mul] at h2
    rw [ad_complex_of_real, rat_cast_matrix_via_real]; exact h2
  have complex_derivative_eq : ad D.L ℂ (block_mem_lie_algebra_iff x) ^ 3 = -ad D.L ℂ (block_mem_lie_algebra_iff x) := by
    have h_mem_1423 : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hm.1.1
    have h2 := congrArg Complex.ofRealHom.mapMatrix h_mem_1423.1
    rw [map_pow, map_neg] at h2
    rw [ad_complex_of_real]; exact h2
  have h1 : ∀ z, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z = z → ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ z = 0 := fun z hz => by
    have commuting_matrix_polynomial_relation := hL.2 z hz
    clear hz
    induction commuting_matrix_polynomial_relation using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      show ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ (fun k => ((a k : ℚ) : ℂ)) = 0
      have e : (fun k => ((a k : ℚ) : ℂ)) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) := by ext; simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]
      rw [e, ad_complex_of_real, complexify_mul_vec_5, ad_residue_eq_zero hm (Submodule.subset_span ⟨a, ha, rfl⟩)]
      ext; simp [block_mem_lie_algebra_iff]
    | zero => simp
    | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
    | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have key : ∀ b : ℂ, b ≠ 1 → ∀ z : complex_coordinate_condition D.n ℂ, z ≠ 0 → integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z = b • z →
      ∃ k : ℤ, Complex.I • (ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ z) = (k : ℂ) • z := by
    intro b hb z h_loc_8439 hz
    set A := ad D.L ℂ (block_mem_lie_algebra_iff x) with hA
    have h_loc_7099 : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ (A *ᵥ z) = b • (A *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
    obtain ⟨l, hl⟩ := hL.1 b hb z (A *ᵥ z) h_loc_8439 hz h_loc_7099
    have spe_100 : A ^ 3 *ᵥ z = A *ᵥ (A *ᵥ (A *ᵥ z)) := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 : A ^ 3 *ᵥ z = (l * l * l) • z := by
      rw [spe_100, hl, Matrix.mulVec_smul, hl, smul_smul, Matrix.mulVec_smul, hl, smul_smul]
    have h_loc_24669 : A ^ 3 *ᵥ z = (-l) • z := by rw [complex_derivative_eq, Matrix.neg_mulVec, hl, neg_smul]
    have h_loc_12444 : l * l * l = -l := smul_left_injective ℂ h_loc_8439 (h3.symm.trans h_loc_24669)
    have hk : ∃ k : ℤ, Complex.I * l = k := by
      have h4 : l * (l ^ 2 + 1) = 0 := by linear_combination h_loc_12444
      rcases mul_eq_zero.1 h4 with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · have h5 : (Complex.I * l - 1) * (Complex.I * l + 1) = 0 := by
          linear_combination (-1 : ℂ) * h + l ^ 2 * Complex.I_sq
        rcases mul_eq_zero.1 h5 with abv_100 | abv_100
        · exact ⟨1, by push_cast; linear_combination abv_100⟩
        · exact ⟨-1, by push_cast; linear_combination abv_100⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, by rw [hl, smul_smul, hk]⟩
  have szp_100 : ∀ b : ℂ, ∃ k : ℤ, ∀ z, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z = b • z →
      Complex.I • (ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ z) = (k : ℂ) • z := by
    intro b
    by_cases hb : b = 1
    · refine ⟨0, fun z hz => ?_⟩
      rw [h1 z (by rw [hz, hb, one_smul]), smul_zero]; simp
    · by_cases hex : ∃ z₀ : complex_coordinate_condition D.n ℂ, z₀ ≠ 0 ∧ integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z₀ = b • z₀
      · obtain ⟨z₀, hz₀, h_arg_1843⟩ := hex
        obtain ⟨k, hk⟩ := key b hb z₀ hz₀ h_arg_1843
        refine ⟨k, fun z hz => ?_⟩
        obtain ⟨c, hc⟩ := hL.1 b hb z₀ z hz₀ h_arg_1843 hz
        rw [hc, Matrix.mulVec_smul, smul_comm Complex.I c, hk, smul_comm c]
      · refine ⟨0, fun z hz => ?_⟩
        by_cases h_loc_8439 : z = 0
        · simp [h_loc_8439]
        · exact absurd ⟨z, h_loc_8439, hz⟩ hex
  choose wt hwt using szp_100
  exact ⟨wt, fun z b hz => by rw [hI]; exact hwt b z hz⟩

theorem weighted_pullback_identity (D : IsHypersurfacePresentation) : integral_matrix_polynomial_bound.WeightedPullbackData D D 1 1 := by
  have h1 : (1 : transform_compatible D.n ℚ).map (Rat.cast : ℚ → ℝ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine ⟨one_pos, ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, 1,
    ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, Matrix.mul_one 1, Matrix.mul_one 1,
    fun i j => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp

theorem valuation_analytic_polynomial : even_theta_condition_of_analytic_hypotheses := by
  intro h_le_902 h_loc_15776 h_arg_8843 h_arg_5846 h_arg_12082 S h_loc_14483 D aeval_factorization
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := h_loc_14483 D aeval_factorization
  obtain ⟨c₁, -, hF⟩ := h_arg_12082 D (S.C D) g aeval_factorization
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨h_loc_18302, dif_105, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 dif_105
  have hX : x ∈ D.X := hm.1.1
  have trace_bound_of_entry_bounds : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ₀ x = x := fixed_of_fixed_on_subspace hm hfix
  have h_linIndep_16 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := h_loc_18302.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := trace_bound_of_entry_bounds
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have h_loc_12425 : D.Hom D δ₀⁻¹ :=
    (h_arg_8843 D x hX δ₀⁻¹ h_linIndep_16 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, h_diff_20⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have h_loc_2456 : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := exists_nat_mul_integral h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose exists_continuous_polynomial_divided_difference h_loc_4993 h_arg_14366 using h_loc_2456
  obtain ⟨P, hP, h_loc_13041⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ definable_coordinate_bounds δ₀, ∀ b' ∈ definable_coordinate_bounds δ₀, exists_continuous_polynomial_divided_difference (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, exists_continuous_polynomial_divided_difference (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => h_loc_4993 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => exists_continuous_polynomial_divided_difference (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, exists_continuous_polynomial_divided_difference (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw h_mem_44 => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have h_loc_10654 : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have h_lt_450 : c + c₁ + 1 < q := by
    by_contra hle
    exact h_loc_10654 _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have val_151 : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) ha)⟩
  have h_loc_4452 : w.σ ζ = ζ := frobenius_fixes_of_one val_151 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, h_loc_3428⟩ := hE q w (by omega) hw.1 h_loc_4452
  have h_ne_zero_818 := hF q e h_loc_3428 (by omega)
  have h_loc_1609 : EquivariantDomainMap e x δ₀ := by
    obtain ⟨wt, hwt⟩ := ad_eigenvalue_of_block_weight hm hs
    refine ⟨e.cm x hX (sd_eq_zero_of_root_coordinate hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (h_loc_10654 d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, h_loc_18302, δ₀⁻¹, h_loc_12425, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨denominator_cleared_of_dvd _ (h_diff_20 i j).1, denominator_cleared_of_dvd _ (h_diff_20 j i).2⟩⟩, trace_bound_of_entry_bounds, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀))
          (IntermediateField.subset_adjoin ℚ (definable_coordinate_bounds δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases h_ne_zero_1195 : b = b'
    · rw [h_ne_zero_1195]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have h_loc_14205 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub h_loc_14205).isAlgebraic.inv.isIntegral
      have h1 := abs_le_one_of_integral_1 e.v.nonarchimedean_sum_le_one_mul (h_arg_14366 _ hint)
      have h2 := padic_abs_nat_of_not_dvd e.v (h_loc_10654 _ ((h_loc_13041 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 h_ne_zero_1195)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, h_loc_2998⟩, hαx, h_loc_1912, h_le_7000⟩ := h_ne_zero_818 x δ₀ h_loc_1609 x u h_mem_44
  refine ⟨α, ⟨h_loc_2998.2.1, ?_, ?_⟩, h_loc_1912, fun z k a h_loc_8439 integral_linear_independence hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := h_loc_2998
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, h_le_3771⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : complex_coordinate_condition D.n ℤ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (denominator_cleared_of_dvd _ (h_le_3771 i))
    have h_loc_5765 : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') = 0 := by
      rw [ha']; exact ad_residue_eq_zero hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := h_le_902 D (S.C D) e.v.σ x u h_mem_44 a' h_loc_5765
    suffices hs' : α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra eva_108
    have hr : (α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') i - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' i ≠ 0 := sub_ne_zero.2 eva_108
    have hs0 : ((α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') i - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, h_arg_5195⟩ : ∃ r : ℚ, r = (α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') i - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' i := ⟨_, rfl⟩
    rw [← h_arg_5195] at hs0
    obtain ⟨M, h_arg_5284⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have first_period_eq : 0 < M := by rw [h_arg_5284]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (h_arg_5284 ▸ h))))
    obtain ⟨sec_103, A, hA⟩ := h_loc_1912 M first_period_eq hMq
    obtain ⟨K1, hK1⟩ := hT M i first_period_eq
    have e1 := congrFun (congrArg (· *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, invariant_under_mul_vec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have h_loc_4700 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ sec_103 * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ sec_103 * K1) := by
      rw [h_arg_5195]
      have h0 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ sec_103 * h_loc_4700
    have int_109 : ((q : ℤ) ^ sec_103 * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ sec_103 * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ sec_103 * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ sec_103 * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have h_loc_17015 : M ∣ q ^ sec_103 * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ int_109.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h_loc_17564 : M ∣ r.num.natAbs := (hMq.pow_right sec_103).dvd_of_dvd_mul_left h_loc_17015
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) h_loc_17564
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have abv_100 : r.num.natAbs < M := by rw [h_arg_5284]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 abv_100)
  · exact h_le_7000 1 1 (Nat.coprime_one_left q) (weighted_pullback_identity D)
      (by show (1 : transform_compatible D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a h_loc_8439 integral_linear_independence (by rw [Matrix.one_mul]; exact hza)

end finite_scale_index.has_prescribed_valuation_exponents
