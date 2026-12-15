import P.ExistsCommonFieldEmbeddings_M93345
import P.ThetaValueTable_M68268
import P.UniformBoundOnCompactFlats_M62131
import P.ExistsAuxiliaryOfOrbitApproximation_M19408

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module NumberField Height

theorem mem_104 (e : rational_alg_closure →+* ℂ) {ι : Type} {v : ι → rational_alg_closure} {S : Set (ι →
    rational_alg_closure)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span rational_alg_closure S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ :=
    (Algebra.linearMap rational_alg_closure ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → rational_alg_closure) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span rational_alg_closure S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      exact fun c => h.elim fun y q =>
        q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem exi_117 {K : Type} [Field K] [NumberField K] (i : K →+* rational_alg_closure) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) :
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H :=
    hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact mul_height_le_of_log_height_le_1 (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, h_diff_67, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_,
    natDegree_comp_le.trans ((Nat.mul_le_mul deg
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
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_diff_67.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem Wei_100.lar_100 {g N M r : ℕ} {Ω} {F : period_coordinate_space (Fin g) →
    ℂ} (hF : Wei_100 N Ω r F) (h : is_period_matrix Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : paired_residue_indices (Fin g) (N * M),
      F (torsion_card_le_degree_pow M (integer_series_to_laurent l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.adjoint_orbit_denominator_bound h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := exists_laurent_congruence (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show integer_series_to_laurent (0 : paired_residue_indices (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (torsion_card_le_degree_pow M (integer_series_to_laurent a))
  rw [z, stable_of_integral_pairing, show torsion_card_le_degree_pow M (integer_series_to_laurent a) + _ = torsion_card_le_degree_pow M l by
    rw [hq, torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_lattice_vector_add, period_lattice_vector_zsmul, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : padic_galois_group} {A : AbelianVariety_2 K} {e : rational_alg_closure →+* ℂ} {g k : ℕ}
    {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (integral_realization_type A (e.comp (algebraMap K rational_alg_closure))) (fixing_subgroup (e '' K))}

theorem Com_100.Isc_100.lattice_condition_of_compatible_chart (c : F.Isc_100 X) : lattice_matrix_condition F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have exists_pow_fix_of_is_algebraic (m : polynomial_map_family_condition g → ℤ) :
      period_vector X.Ω (period_lattice_vector (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, period_vector]
    rfl
  refine ⟨X.exi_130, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (exists_pow_fix_of_is_algebraic (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (exists_pow_fix_of_is_algebraic m)).symm.trans
      ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem Com_100.Isc_100.wit_101 (c : F.Isc_100 X) {σ : fixing_subgroup (e '' K)}
    {γ : faltings_field_data K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : faltings_model_data A) :
    X.action σ (integral_realization_type.map_abelian_variety_points A e rfl P) = integral_realization_type.map_abelian_variety_points A e rfl (γ • P) := by
  refine integral_realization_type.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (spec_map e) P.point_morphism) =
    CategoryTheory.CategoryStruct.comp (spec_map e)
      (CategoryTheory.CategoryStruct.comp (spec_map (γ.1 : rational_alg_closure →+* rational_alg_closure))
        P.point_morphism)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : rational_alg_closure →+* rational_alg_closure) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext
    fun z => (h z).symm]

theorem Com_100.Isc_100.nor_100 (c : F.Isc_100 X) {ψ} (h : ∀ σ,
    X.mat_104 σ ψ ψ) {x} (hx : X.map x = 0) {z : rational_alg_closure}
    (hz : e z = ψ (4 • x)) (s : faltings_field_data K) (fix : ∀ P : faltings_model_data A, 4 ^ 2 • P = 0 →
      s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := exists_complex_automorphism_extending_2 e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.product_geodesic_apply (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by
    rw [← map_nsmul, o, hx])
  let τ : fixing_subgroup (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.wit_101 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem com_123 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K,
    place_action_condition n z)
    (good : ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), n < E.p →
      padic_embedding_condition A w) {z : rational_alg_closure}
    (h : ∀ s : faltings_field_data K, (∀ P : faltings_model_data A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) :
      place_action_condition n z := by
  intro p _ ι γ lt fr
  let E : PadicClosureEmbedding (Place_1.height_one_prime (ι.comp (algebraMap K rational_alg_closure))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  let s : faltings_field_data K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ place_exponent_condition (Place_1.height_one_prime (ι.comp (algebraMap K rational_alg_closure)))
    (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.prime_condition_iff_dvd _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow
      (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open CategoryTheory in
theorem The_100.Isw_100.the_101 {m : ℕ} {C : The_100 g k m} {A' : AbelianVariety_2 K}
    (h : C.Isw_100 A')
    (i : Isomorphic_1 A A') : C.Isw_100 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : faltings_model_data A, (φ P).point_morphism = P.point_morphism ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨AffineRatioCover.exi_108 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AffineRatioCover.pullback_point_condition_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (AffineRatioCover.pullback_point_condition_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.point_morphism_1 ≫ f.inv), (AffineRatioCover.pullback_point_condition_iff c f _ y).2 ?_⟩
    have : P.point_morphism = ((P.point_morphism_1 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : base_field →+* ℂ}

def period_lattice_hom (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ period_coordinate_space (Fin g) :=
  .mk' period_lattice_vector period_lattice_vector_add

noncomputable def quotient_invariant_family (h : is_period_matrix Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g →
    ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : SeparatingFormFamily g k (period_coordinate_space (Fin g) ⧸ L.map (period_lattice_hom g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  exi_130 := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (period_lattice_hom g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨theta_value_1 Ω, h.period_matrix_level_one, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.theta_parity_transformation _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem linear_independent_of_constants (h : is_period_matrix Ω) (infinite_place_bounds_1 : κ ≠ 0) (alg : ∀ b,
    IsAlgebraic ℚ (theta_coefficient 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : paired_residue_indices (Fin g) N) :
      IsAlgebraic ℚ (exi_109 N Ω (torsion_card_le_degree_pow M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := normalized_generic_point_eq_exp h M₀ hM l b
  rw [q, mul_div_assoc, ← phase_int_mul]
  refine IsAlgebraic.mul (by simpa using complex_phase_is_algebraic (n * (1 / M ^ (2 : ℕ))))
    (algebraic_of_fourth_power_relations (α := paired_residue_indices (Fin g) 2) (y := fun s => theta_coefficient M Ω s / κ) (fun s =>
      ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := theta_fourth_power_expansion h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (theta_constant Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (complex_phase_ne_zero _)).2 (theta_coefficient_eq_phase_mul_constant h (t d)), mul_div_assoc]
    exact (complex_phase_is_algebraic _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (theta_coefficient M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace SeparatingFormFamily

variable {C : Type} [AddCommGroup C] {X : SeparatingFormFamily g k C ⊥}

theorem LatticeThetaFunction.form_transform_self {F : period_coordinate_space (Fin g) → ℂ} (h : X.LatticeThetaFunction F) (σ) :
    X.mat_104 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := SeparatingFormFamily.real_pairing_integral_of_mem_ker e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.periodic_of_integral_pairing (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [real_pairing_nsmul_right] at hz
  rw [real_pairing_nsmul_left, real_pairing_nsmul_right]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem exists_generic_torsion_point (infinite_place_bounds_1 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (theta_coefficient 8 X.Ω b / κ)) {w : paired_residue_indices (Fin g) (16 * k * M) →
      paired_residue_indices (Fin g) (16 * k) → base_field}
    (hw : ∀ l b, exi_109 (16 * k) X.Ω (torsion_card_le_degree_pow M (integer_series_to_laurent l)) b = κ * e (w l b)) {v : Fin m → _ →
      base_field}
    (span : Submodule.span base_field (Set.range v) =
      Submodule.span base_field ((fun b l =>
        w l b) '' {b | derivation_coordinate_condition X.map.ker ((16 : ℝ) • residue_period_coordinates b)})) :
    ∃ ψ : Fin m → period_coordinate_space (Fin g) → ℂ, X.TranslationInvariantForms ψ ∧
      (∀ i l, ψ i (torsion_card_le_degree_pow M (integer_series_to_laurent l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.LatticeThetaFunction F) (h' : X.LatticeThetaFunction G) : X.LatticeThetaFunction (F + G) :=
    ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.LatticeThetaFunction 0 := by simpa using (SeparatingFormFamily.theta_value_is_lattice_theta (X := X)).smul 0
  have value {b} (hb : derivation_coordinate_condition X.map.ker ((16 : ℝ) • residue_period_coordinates b)) (x) :
    X.base_estimate_of_norm_transform b x = exi_109 (16 * k) X.Ω x b := by
    rw [base_estimate_of_norm_transform, ite_eq_left hb, period_coordinate_eval_eq X.exi_130]
  have lift : ∀ u ∈ Submodule.span base_field (Set.range v), ∃ F, X.LatticeThetaFunction F ∧
    (∀ l, F (torsion_card_le_degree_pow M (integer_series_to_laurent l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (base_estimate_is_theta_function b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ infinite_place_bounds_1]
      · obtain ⟨l, hl⟩ := X.integral _ (map_nsmul_zero_of_dvd hx (dvd_mul_left n M))
        obtain rfl : x = torsion_card_le_degree_pow (M * n) l := by
          rw [torsion_card_le_degree_pow, ← hl, ← Nat.cast_smul_eq_nsmul ℝ,
            inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact linear_independent_of_constants X.exi_130 infinite_place_bounds_1 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by
        simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).form_transform_self σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : derivation_coordinate_condition X.map.ker ((16 : ℝ) • residue_period_coordinates b)
  swap
  · rw [base_estimate_of_norm_transform, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ :=
    (Submodule.mem_span_range_iff_exists_fun base_field).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (base_estimate_is_theta_function b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ =>
    add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).weighted_frame_of_homogeneous_eval.lar_100 X.exi_130
      (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum,
          mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem IntegralProjectiveFamily.torsion_relation_evaluation {ψ : Fin m → period_coordinate_space (Fin g) → ℂ} {f Λ} (h : X.IntegralProjectiveFamily ψ f Λ)
    (s : X.TranslationInvariantForms ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * polynomial_level_bound g (16 * k) ∣ M) {v : Fin m → paired_residue_indices (Fin g) (16 * k * M) →
      base_field}
    (val : ∀ i l, ψ i (torsion_card_le_degree_pow M (integer_series_to_laurent l)) = e (v i l))
      {S : Set ((Fin (polynomial_level_bound g (16 * k)) → Fin m) → base_field)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span base_field S) {y : Fin m →
      ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (polynomial_level_bound g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
        isHomogeneous_X ℂ (μ j)) _
    have sec := Wei_100.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).weighted_frame_of_homogeneous_eval) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.lar_100 X.exi_130 (Even.mul_right (by
      decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.exists_auxiliary_of_orbit_approximation s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := plane_point_data.exists_fourier_family _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize polynomial_level_bound g (16 * k) = d at *
    refine ne ((operator_compatibility.linear_relations_base_change_iff e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j,
      v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by
        simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end SeparatingFormFamily

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g k m n : ℕ} {K : faltings_data}

theorem mem_period_subgroup_iff_1 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ period_subgroup_locus Ω ↔ ∃ l, period_vector Ω (period_lattice_vector l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      period_vector Ω (period_lattice_vector (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [period_vector, period_lattice_vector, complexify_vector_1, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, wed_100⟩ => ⟨_, (e v).symm.trans wed_100⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem exists_residue_smul {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    (b : paired_residue_indices (Fin g) r) :
    ∃ b' : paired_residue_indices (Fin g) t, integer_series_to_laurent b' = s • integer_series_to_laurent b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [integer_series_to_laurent, f]⟩

namespace The_100

variable (c : The_100 g k m)

def dis_101 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) :=
  .closure {x | ∃ a ∈ c.classes, ∃ t, x = integer_series_to_laurent a + k • t}

theorem period_lattice_scaled_coordinates (k₀ : k ≠ 0) (b : paired_residue_indices (Fin g) (16 * k)) :
    c.invariant_moment_condition b ↔ derivation_coordinate_condition (c.dis_101.map (period_lattice_hom g)) ((16 : ℝ) • residue_period_coordinates b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, real_pairing ((16 : ℝ) • residue_period_coordinates b) (period_lattice_hom g l) = z) ↔
    (k : ℤ) ∣ (integer_series_to_laurent b).1 ⬝ᵥ l.2 - (integer_series_to_laurent b).2 ⬝ᵥ l.1 := by
    rw [residue_vector_eq_inv_smul_period, smul_smul, real_pairing_smul_left_1,
      show period_lattice_hom g l = period_lattice_vector l from rfl, real_pairing_period_vectors,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
      dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q =>
    simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p =>
    simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end The_100

end NumberFieldEmbeddings_1

end
