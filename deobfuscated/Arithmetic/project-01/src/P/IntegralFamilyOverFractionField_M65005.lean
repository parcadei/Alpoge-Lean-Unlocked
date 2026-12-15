module
public import P.ExistsScalarPreimage_M22181
public import P.SumMapProductsFactor_M43694

@[expose] public section

noncomputable section
open w_arith.AbelianHeights_1.Dual NumberField Module
namespace w_arith.AbelianHeights_1.RelativeForm_1
open IntegralGenerators_2
open scoped nonZeroDivisors

theorem exists_integral_trace_denominator (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    ∃ (n : ℕ) (θ θ' : Fin n → L), (∀ j, IsIntegral ℤ (θ j) ∧
      IsIntegral ℤ ((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) : L) * θ' j)) ∧
        ∀ x, ∑ j, Algebra.trace K L (θ' j * x) • θ j = x := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (𝓞 K) (𝓞 L)
  have := Module.finitePresentation_of_finite (𝓞 K) (𝓞 L)
  have := Module.Flat.projective_of_finitePresentation (R := 𝓞 K) (M := 𝓞 L)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f .id hf
  have := IsIntegralClosure.isLocalization (𝓞 K) K L (𝓞 L)
  have change := IsLocalizedModule.isBaseChange (𝓞 K)⁰ K (IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L).toLinearMap
  choose θ' h_loc_10794 using fun j => ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).surjective
    (change.lift (Algebra.linearMap (𝓞 K) K ∘ₗ .proj j ∘ₗ s))
  have value (j) (y : 𝓞 L) : Algebra.trace K L (θ' j * y) = s y j :=
    (LinearMap.congr_fun (h_loc_10794 j) _).trans (change.lift_eq _ y)
  refine ⟨n, fun j => f (Pi.single j 1), θ', fun j => ⟨RingOfIntegers.isIntegral_coe _, ?_⟩, fun x => ?_⟩
  · have mem : (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) : L) ∈ 1 / Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L) := by
      rw [← coeSubmodule_differentIdeal (𝓞 K) K (𝓞 L)]
      exact ⟨_, Ideal.absNorm_mem _, by simp⟩
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 (Submodule.mem_div_iff_forall_mul_mem.1 mem (θ' j)
      (Submodule.mem_traceDual.2 fun a ha => (Submodule.mem_one.1 ha).elim fun y e => e ▸ ⟨_, (value j y).symm⟩))
    exact hy ▸ RingOfIntegers.isIntegral_coe y
  · induction x using change.inductionOn with
    | tmul y =>
      have e := congrArg (algebraMap (𝓞 L) L) ((LinearMap.pi_apply_eq_sum_univ f (s y)).symm.trans
        (LinearMap.congr_fun hs y))
      rw [map_sum] at e
      refine (Finset.sum_congr rfl fun j _ => (congrArg (· • _) (value j y)).trans ?_).trans e
      rw [show (fun i => if j = i then 1 else 0) = (Pi.single j 1 : Fin n → 𝓞 K) from funext fun i => by
        simp [Pi.single_apply, eq_comm], Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    | smul c x h => simp only [mul_smul_comm, map_smul, smul_assoc, ← Finset.smul_sum, h]
    | add x y h h' => simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, h, h']

open Classical in
theorem trace_dual_embedding_orthogonality {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} {θ θ' : Fin n → L}
    (dual : ∀ x, ∑ j, Algebra.trace K L (θ' j * x) • θ j = x) (φ ψ : L →+* ℂ)
    (h : ∀ c, φ (algebraMap K L c) = ψ (algebraMap K L c)) : ∑ j, φ (θ j) * ψ (θ' j) = if φ = ψ then 1 else 0 := by
  let := (ψ.comp (algebraMap K L)).toAlgebra
  let φ' : L →ₐ[K] ℂ := ⟨φ, h⟩
  refine (sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap K L ℂ)
    (fun χ => ∑ j, φ' (θ j) * χ (θ' j) - if φ' = χ then 1 else 0) (LinearMap.ext fun x => ?_) ⟨ψ, fun _ => rfl⟩)).trans
      (if_congr (AlgHom.ext_iff.trans RingHom.ext_iff.symm) rfl rfl)
  have e := congrArg φ' (dual x)
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, trace_eq_sum_embeddings ℂ, Finset.sum_mul] at e
  rw [Finset.sum_comm] at e
  simpa [sub_smul, Finset.sum_mul, Finset.mul_sum, sub_eq_zero, mul_comm, mul_left_comm] using e

variable [Algebra base_field ℂ] {K : Ground_1}

variable (K) in
structure IntegralDualFamily (L : Ground_1) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → base_field) : Prop where
  exists_int_of_linear_tests : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, preserves_edge_data σ K → ¬preserves_edge_data σ L → ∑ j, σ (algebraMap base_field ℂ (θ j)) * algebraMap base_field ℂ (θ' j) = 0

theorem exists_relative_discriminant_log_formula {L : Ground_1} [NumberField K] [NumberField L] (le : K ≤ L) :
    ∃ (m n : ℕ) (θ θ' : Fin n → base_field), m ≠ 0 ∧ IntegralDualFamily K L m θ θ' ∧ Real.log m =
      finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) := by
  classical
  let := (IntermediateField.inclusion le).toRingHom.toAlgebra
  obtain ⟨n, θ, θ', exists_int_of_linear_tests, dual⟩ := exists_integral_trace_denominator K L
  have tower_1 := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have m₀ := left_ne_zero_of_mul (tower_1 ▸ Int.natAbs_ne_zero.2 (discr_ne_zero L))
  refine ⟨_, n, fun j => θ j, fun j => θ' j, m₀, ⟨fun j => ⟨(θ j).2, (exists_int_of_linear_tests j).1.algebraMap (B := base_field),
    by simpa using (exists_int_of_linear_tests j).2.algebraMap (B := base_field)⟩, (algebraMap base_field ℂ).injective ?_, fun σ hK hL =>
      (trace_dual_embedding_orthogonality dual ((σ : ℂ →+* ℂ).comp (exists_valuation_adapted_coordinates L)) (exists_valuation_adapted_coordinates L) hK).trans (if_neg fun e => hL fun c => RingHom.congr_fun e c)⟩, ?_⟩
  · simpa using trace_dual_embedding_orthogonality dual (exists_valuation_adapted_coordinates L) (exists_valuation_adapted_coordinates L) fun _ => rfl
  have e := congrArg (fun x : ℕ => Real.log x) tower_1
  have K₀ : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have L₀ : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] at e
  rw [e, Real.log_mul (Nat.cast_ne_zero.2 m₀) (by simp [discr_ne_zero]), Real.log_pow, ← finrank_mul_finrank ℚ K L]
  push_cast
  field_simp
  ring

section
open Polynomial

theorem IntegralDualFamily.integral_condition_of_dvd {L : Ground_1} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → base_field}
    (h : IntegralDualFamily K L m θ θ') (hm : m ∣ m') : IntegralDualFamily K L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.exists_int_of_linear_tests j).1, (h.exists_int_of_linear_tests j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.exists_int_of_linear_tests j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := base_field) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem IntegralDualFamily.separability_of_monic_family {L L' : Ground_1} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → base_field} (hd : IntegralDualFamily K L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → base_field[X]) (α s : R → base_field) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (h_mem_1872 : L ≤ L')
    (h_arg_2753 : ∀ x, α x ∈ L')
    (hfix : ∀ σ, preserves_edge_data σ L → (∀ x, σ (algebraMap base_field ℂ (α x)) = algebraMap base_field ℂ (α x)) → preserves_edge_data σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ h_loc_19482 : J' → base_field), IntegralDualFamily K L' (m * n ^ Fintype.card R) ϑ h_loc_19482 := by
  have h_loc_9477 : ∀ x, IsIntegral ℤ (α x) := fun x => is_integral_of_monic_relation (hm x) (fun k => (hf x k).2) (hα x)
  set A : ∀ x, Fin (f x).natDegree → base_field := fun x k => α x ^ (k : ℕ)
  set B : ∀ x, Fin (f x).natDegree → base_field := fun x k => (f x /ₘ (X - C (α x))).coeff k * s x
  refine ⟨J × ((x : R) → Fin (f x).natDegree), inferInstance, fun p => θ p.1 * ∏ x, A x (p.2 x),
    fun p => θ' p.1 * ∏ x, B x (p.2 x), ⟨fun p => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact L'.mul_mem (h_mem_1872 (hd.exists_int_of_linear_tests p.1).1) (prod_mem fun x _ => pow_mem (h_arg_2753 x) _)
  · exact (hd.exists_int_of_linear_tests p.1).2.1.mul (IsIntegral.prod _ fun x _ => (h_loc_9477 x).pow _)
  · have key : ((m * n ^ Fintype.card R : ℕ) : base_field) * (θ' p.1 * ∏ x, B x (p.2 x)) =
        (m * θ' p.1) * ∏ x, (f x /ₘ (X - C (α x))).coeff (p.2 x) * (n * s x) := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    rw [key]
    exact (hd.exists_int_of_linear_tests p.1).2.2.mul (IsIntegral.prod _ fun x _ =>
      (integral_coeff_div_linear (fun k => (hf x k).2) (h_loc_9477 x) _).mul (hns x))
  · have := sum_map_products_factor (RingHom.id base_field) (RingHom.id base_field) θ θ' A B
    simp only [RingHom.id_apply] at this
    rw [this, hd.one, one_mul]
    refine Finset.prod_eq_one fun x _ => ?_
    simpa using root_embedding_sum (RingHom.id base_field) (RingHom.id base_field) (hα x) (hs x) fun k => rfl
  · intro σ hK hσ
    have := sum_map_products_factor ((σ : ℂ →+* ℂ).comp (algebraMap base_field ℂ)) (algebraMap base_field ℂ) θ θ' A B
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [this]
    by_cases hL : preserves_edge_data σ L
    · obtain ⟨x, hx⟩ : ∃ x, σ (algebraMap base_field ℂ (α x)) ≠ algebraMap base_field ℂ (α x) := by
        by_contra! h
        exact hσ (hfix σ hL h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
      simpa [A, B, hx] using root_embedding_sum ((σ : ℂ →+* ℂ).comp (algebraMap base_field ℂ)) (algebraMap base_field ℂ) (hα x) (hs x)
        fun k => hL ⟨_, (hf x k).1⟩
    · rw [hd.zero σ hK hL, zero_mul]

theorem IntegralDualFamily.integral_family_over_fraction_field {L : Ground_1} [NumberField L] {m : ℕ} {J : Type} [Fintype J] {θ θ' : J → base_field}
    (hd : IntegralDualFamily K L m θ θ') {ι : Type} [Fintype ι] {G δ n : ℕ} {u₀} {l : ι → MvPolynomial (Fin G) base_field}
    {Φ : ι → _} (hn : n ≠ 0) (hΦ : ∀ i, IntegralMonicRelation L δ n u₀ (l i) (Φ i)) :
    ∃ (L' : Ground_1) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → base_field), L ≤ L' ∧
      (∀ i α, ((Φ i).map (eval_nested_mv_polynomial u₀)).IsRoot α → α ∈ L') ∧ IntegralDualFamily K L' (m * n ^ (Fintype.card ι * δ)) θ θ' := by
  classical
  choose a b r hab heq height_ratio_le using fun i => (hΦ i).simple
  choose c hc uniform_point_valuation_bound using height_ratio_le
  set f : ι → base_field[X] := fun i => (Φ i).map (eval_nested_mv_polynomial u₀) with h_arg_5757
  have hn' : (n : base_field) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : ∀ i, (f i).Monic := fun i => (hΦ i).monic.map _
  have hf : ∀ i k, (f i).coeff k ∈ L ∧ IsIntegral ℤ ((f i).coeff k) := fun i k => by
    rw [h_arg_5757, coeff_map]
    exact nested_eval_mem_and_integral ((hΦ i).exists_int_of_linear_tests.2 k) u₀
  have h_loc_18740 : ∀ i k, IsIntegral ℤ (((b i).map (eval_nested_mv_polynomial u₀)).coeff k) := fun i k => by
    rw [coeff_map]
    exact (nested_eval_mem_and_integral (hab i k).2 u₀).2
  have hbf : ∀ i α, (f i).IsRoot α →
      ((b i).map (eval_nested_mv_polynomial u₀)).eval α * (f i).derivative.eval α = eval_nested_mv_polynomial u₀ (r i) := by
    intro i α hα
    have h := congrArg (fun P => (P.map (eval_nested_mv_polynomial u₀)).eval α) (heq i)
    have h0 : ((Φ i).map (eval_nested_mv_polynomial u₀)).eval α = 0 := hα
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, map_C, eval_add, eval_mul, eval_C, h0,
      mul_zero, zero_add] at h
    exact h
  have scaled_root_bound : ∀ i α, α ∈ (f i).roots.toFinset ↔ (f i).IsRoot α := fun i α => by
    rw [Multiset.mem_toFinset, mem_roots (hm i).ne_zero]
  set S : Finset base_field := Finset.univ.biUnion fun i => (f i).roots.toFinset
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set base_field)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L' : Ground_1 := L ⊔ IntermediateField.adjoin ℚ (S : Set base_field)
  have : NumberField L' := { }
  have h_mem_1457 : ∀ i α, (f i).IsRoot α → α ∈ L' := fun i α h => (le_sup_right : _ ≤ L')
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (scaled_root_bound i α).2 h⟩))
  let R := Σ i : ι, {α // α ∈ (f i).roots.toFinset}
  have hcard : Fintype.card R ≤ Fintype.card ι * δ := by
    rw [Fintype.card_sigma]
    calc ∑ i, Fintype.card {α // α ∈ (f i).roots.toFinset} ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_coe]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hΦ i).degree))
      _ = Fintype.card ι * δ := by simp
  have hs : ∀ x : R, (f x.1).derivative.eval (x.2 : base_field) *
      (((b x.1).map (eval_nested_mv_polynomial u₀)).eval (x.2 : base_field) * c x.1 / n) = 1 := by
    rintro ⟨i, α, hα⟩
    have h1 := hbf i α ((scaled_root_bound i α).1 hα)
    calc (f i).derivative.eval α * (((b i).map (eval_nested_mv_polynomial u₀)).eval α * c i / n)
        = ((b i).map (eval_nested_mv_polynomial u₀)).eval α * (f i).derivative.eval α * c i / n := by ring
      _ = 1 := by rw [h1, uniform_point_valuation_bound i, div_self hn']
  have hns : ∀ x : R, IsIntegral ℤ ((n : base_field) * (((b x.1).map (eval_nested_mv_polynomial u₀)).eval (x.2 : base_field) * c x.1 / n)) := by
    rintro ⟨i, α, hα⟩
    have h2 : (n : base_field) * (((b i).map (eval_nested_mv_polynomial u₀)).eval α * c i / n) = ((b i).map (eval_nested_mv_polynomial u₀)).eval α * c i := by
      field_simp
    rw [h2]
    exact (is_integral_eval_of_coeff (h_loc_18740 i) (is_integral_of_monic_relation (hm i) (fun k => (hf i k).2) ((scaled_root_bound i α).1 hα))).mul (hc i)
  have hfix : ∀ σ, preserves_edge_data σ L → (∀ x : R, σ (algebraMap base_field ℂ x.2) = algebraMap base_field ℂ x.2) → preserves_edge_data σ L' := by
    intro σ hL hR
    have hle : L' ≤ conjugate_intermediate_field σ := sup_le (fun y hy => hL ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.2 fun y hy => by
      obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
      exact mem_conjugate_intermediate_field_iff_fixed.2 (hR ⟨i, y, hy⟩))
    exact fun y => hle y.2
  obtain ⟨J', _, ϑ, h_loc_19482, hd'⟩ := hd.separability_of_monic_family (L' := L') (n := n) (R := R) (fun x => f x.1) (fun x => (x.2 : base_field))
    (fun x => ((b x.1).map (eval_nested_mv_polynomial u₀)).eval (x.2 : base_field) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (scaled_root_bound _ _).1 x.2.2) hs hns le_sup_left (fun x => h_mem_1457 _ _ ((scaled_root_bound _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, h_loc_19482, le_sup_left, h_mem_1457,
    hd'.integral_condition_of_dvd (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end

open MvPolynomial in
theorem IntegralDualFamily.theta_differentiability_estimate {L : Ground_1} {m : ℕ} {J I R : Type} [Fintype J] [Fintype R] {θ θ' : J → base_field}
    (hd : IntegralDualFamily K L m θ θ') {T : I × J → ℂ} (τ : R → ℂ ≃+* ℂ) (hT : AlgebraicIndependent base_field T)
    (hK : ∀ r r', preserves_edge_data ((τ r')⁻¹ * τ r) K) (hτ : ∀ r r', preserves_edge_data ((τ r')⁻¹ * τ r) L → r = r') :
    AlgebraicIndependent base_field fun a : R × I => ∑ j, τ a.1 (algebraMap base_field ℂ (θ j)) * T (a.2, j) := by
  classical
  choose c hc using fun (r : R) (j : J) => IntegralCoefficients.exists_scalar_preimage (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => IntegralCoefficients.exists_scalar_preimage (τ r) (θ' j)
  have h_loc_16134 : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap base_field ℂ).injective
    have hsum : algebraMap base_field ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap base_field ℂ (θ j)) * algebraMap base_field ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ (hK r r') fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) base_field := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) base_field →ₐ[base_field] MvPolynomial (R × I) base_field :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id base_field _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h_loc_16134]
    simp
  have hY : AlgebraicIndependent base_field Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have is_unit_of_matrix_base_change := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert is_unit_of_matrix_base_change using 1
  ext a
  simp [Y, map_sum, hc]

end w_arith.AbelianHeights_1.RelativeForm_1
