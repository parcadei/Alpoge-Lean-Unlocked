import P.ExistsExtensionOfBoundedDegree_M09072
import P.ThetaValueTable_M75688

namespace NumberFieldEmbeddings_1

open IdealMatrices int_106 PairedCoreHypotheses ComplexArithmetic.K Matrix Module NumberField Height

theorem mem_104 (e : Alg_100 →+* ℂ) {ι : Type} {v : ι → Alg_100} {S : Set (ι → Alg_100)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span Alg_100 S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ := (Algebra.linearMap Alg_100 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → Alg_100) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span Alg_100 S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h => exact fun c => h.elim fun y q => q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem exi_117 {K : Type} [Field K] [NumberField K] (i : K →+* Alg_100) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) : ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H := hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact mul_height_le_of_log_height_le_1 (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, h_diff_67, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_, natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (h_diff_67.trans hx) ((norm_embedding_le_mul_height_one_1 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_diff_67.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem Wei_100.lar_100 {g N M r : ℕ} {Ω} {F : V (Fin g) → ℂ} (hF : Wei_100 N Ω r F) (h : Adj_101 Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : FiniteRelationWitnesses (Fin g) (N * M), F (torsion_card_le_degree_pow M (AdjointGeneratingTriple.up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.adjoint_orbit_denominator_bound h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := AdjointGeneratingTriple.dist_le_of_rare_residue_error (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show AdjointGeneratingTriple.up (0 : FiniteRelationWitnesses (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (torsion_card_le_degree_pow M (AdjointGeneratingTriple.up a))
  rw [z, trdeg_of_independent_coordinate_polynomials, show torsion_card_le_degree_pow M (AdjointGeneratingTriple.up a) + _ = torsion_card_le_degree_pow M l by
    rw [hq, torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.weierstrass_p_add, AdjointGeneratingTriple.period_pair_smul_1, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : Equ_100} {A : Eff_100.Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ} {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (Eff_100.WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (Eff_100.bou_100 (e '' K))}

theorem Com_100.Isc_100.lattice_condition_of_compatible_chart (c : F.Isc_100 X) : lattice_matrix_condition F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have exists_pow_fix_of_is_algebraic (m : polynomial_map_family_condition g → ℤ) :
      eve_101 X.Ω (exists_kernel_vector_or_bounded_multiplier (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ComplexArithmetic.K.eve_101]
    rfl
  refine ⟨X.exi_130, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (exists_pow_fix_of_is_algebraic (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (exists_pow_fix_of_is_algebraic m)).symm.trans ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem Com_100.Isc_100.wit_101 (c : F.Isc_100 X) {σ : Eff_100.bou_100 (e '' K)} {γ : Eff_100.compatible_group_actions K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : Eff_100.TranslatedThresholdFamily A) :
    X.action σ (Eff_100.WittCoordinateLift.map A e rfl P) = Eff_100.WittCoordinateLift.map A e rfl (γ • P) := by
  refine Eff_100.WittCoordinateLift.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (Eff_100.specMap_1 e) P.derivation_compatibility_of_realizations) =
    CategoryTheory.CategoryStruct.comp (Eff_100.specMap_1 e)
      (CategoryTheory.CategoryStruct.comp (Eff_100.specMap_1 (γ.1 : Alg_100 →+* Alg_100)) P.derivation_compatibility_of_realizations)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : Alg_100 →+* Alg_100) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (h z).symm]

theorem Com_100.Isc_100.nor_100 (c : F.Isc_100 X) {ψ} (h : ∀ σ, X.mat_104 σ ψ ψ) {x} (hx : X.map x = 0) {z : Alg_100}
    (hz : e z = ψ (4 • x)) (s : Eff_100.compatible_group_actions K) (fix : ∀ P : Eff_100.TranslatedThresholdFamily A, 4 ^ 2 • P = 0 → s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := DualLieFrames.T.specialization_comparison e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.product_geodesic_apply (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by rw [← map_nsmul, o, hx])
  let τ : Eff_100.bou_100 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.wit_101 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem com_123 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K, place_action_condition n z)
    (good : ∀ (w : Eff_100.Pad_200 K) (E : Eff_100.TaggedMatrixPreservation w), n < E.p → Eff_100.iterated_derivative_bound A w) {z : Alg_100}
    (h : ∀ s : Eff_100.compatible_group_actions K, (∀ P : Eff_100.TranslatedThresholdFamily A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) : place_action_condition n z := by
  intro p _ ι γ lt fr
  let E : TaggedMatrixPreservation (Int_102.pol_102 (ι.comp (algebraMap K Alg_100))) := ⟨p, ι, fun _ => Iff.rfl⟩
  let s : Eff_100.compatible_group_actions K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ Isr_100 (Int_102.pol_102 (ι.comp (algebraMap K Alg_100))) (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.sub_is_relative_derivation_iff _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open private AffineRatioCover.exi_108 AffineRatioCover.pullback_point_condition_iff from P.ExistsBoundAfterMatrixMap_M10231 in
open CategoryTheory in
theorem The_100.Isw_100.the_101 {m : ℕ} {C : The_100 g k m} {A' : Eff_100.Abe_100 K} (h : C.Isw_100 A')
    (i : Isomorphic_1 A A') : C.Isw_100 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : Eff_100.TranslatedThresholdFamily A, (φ P).derivation_compatibility_of_realizations = P.derivation_compatibility_of_realizations ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨AffineRatioCover.exi_108 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AffineRatioCover.pullback_point_condition_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (AffineRatioCover.pullback_point_condition_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (AffineRatioCover.pullback_point_condition_iff c f _ y).2 ?_⟩
    have : P.derivation_compatibility_of_realizations = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end NumberFieldEmbeddings_1
