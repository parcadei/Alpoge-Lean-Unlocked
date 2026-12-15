import P.ExistsRationalIntertwinerOfWeightVanis_M08427
import P.InvariantSiegelFamily_M82902

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 IsLocalRing
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

section
variable {σ : Type} (V : ValuationSubring ℂ) {F G : MvPowerSeries σ ℂ}
def complex_power_series_subring (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
def reduce_power_series : complex_power_series_subring V σ →+* MvPowerSeries σ (ResidueField V) := (map (residue V)).comp (RingEquiv.ofBijective (map V.subtype).rangeRestrict
  ⟨fun _ _ e => ext fun a => Subtype.ext (congrArg (coeff a) (congrArg Subtype.val e)), RingHom.rangeRestrict_surjective _⟩).symm.toRingHom
variable {V}
theorem compatible_lift_iff_mem_range : CompatibleRingLift V F ↔ F ∈ complex_power_series_subring V σ := ⟨fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩, fun ⟨G, e⟩ a => e ▸ (coeff a G).2⟩
theorem residue_series_map (F : MvPowerSeries σ V) : reduce_power_series V ⟨map V.subtype F, F, rfl⟩ = map (residue V) F :=
  congrArg (map (residue V)) (RingEquiv.symm_apply_apply _ F)
theorem smod_iff_pow_dvd_sub (F : complex_power_series_subring V σ) : WeightedIrreducibilityBounds V F.1 ↔ reduce_power_series V F = 0 := by
  obtain ⟨_, F, rfl⟩ := F
  rw [residue_series_map, MvPowerSeries.ext_iff]
  exact forall_congr' fun a => (period_map_eq_of_normalized (coeff a F)).symm
theorem compatible_ring_lift_mul (h : CompatibleRingLift V F) (h' : CompatibleRingLift V G) : CompatibleRingLift V (F * G) := compatible_lift_iff_mem_range.2 (mul_mem (compatible_lift_iff_mem_range.1 h) (compatible_lift_iff_mem_range.1 h'))
theorem compatible_ring_lift_subst (h : CompatibleRingLift V F) (h' : CompatibleRingLift V G) : CompatibleRingLift V (F - G) := fun a => sub_mem (h a) (h' a)
theorem compatible_ring_lift_const {c : ℂ} (h : c ∈ V) : CompatibleRingLift V (C c : MvPowerSeries σ ℂ) := compatible_lift_iff_mem_range.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem compatible_lift_of_weighted_bounds (h : WeightedIrreducibilityBounds V F) : CompatibleRingLift V F := fun a => mem_image_iff_mul_vec_mem (h a)
theorem jacobian_criterion_add (h : WeightedIrreducibilityBounds V F) (h' : WeightedIrreducibilityBounds V G) : WeightedIrreducibilityBounds V (F + G) := fun a => V.valuation.map_add_lt (h a) (h' a)
theorem weighted_bounds_subst (h : WeightedIrreducibilityBounds V F) (h' : WeightedIrreducibilityBounds V G) : WeightedIrreducibilityBounds V (F - G) := fun a => V.valuation.map_sub_lt (h a) (h' a)
theorem weighted_irreducibility_mul_iff (h : CompatibleRingLift V F) (h' : CompatibleRingLift V G) : WeightedIrreducibilityBounds V (F * G) ↔ WeightedIrreducibilityBounds V F ∨ WeightedIrreducibilityBounds V G := by
  have := smod_iff_pow_dvd_sub ((⟨F, compatible_lift_iff_mem_range.1 h⟩ : complex_power_series_subring V σ) * ⟨G, compatible_lift_iff_mem_range.1 h'⟩)
  rwa [map_mul, mul_eq_zero, ← smod_iff_pow_dvd_sub, ← smod_iff_pow_dvd_sub] at this
theorem weighted_bounds_mul (h : WeightedIrreducibilityBounds V F) (h' : CompatibleRingLift V G) : WeightedIrreducibilityBounds V (F * G) := (weighted_irreducibility_mul_iff (compatible_lift_of_weighted_bounds h) h').2 (.inl h)
theorem subst_preserves_irreducibility_bounds {σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, CompatibleRingLift V (a i)) :
    (CompatibleRingLift V F → CompatibleRingLift V (subst a F)) ∧ (WeightedIrreducibilityBounds V F → WeightedIrreducibilityBounds V (subst a F)) := by
  have k : ∀ d : σ →₀ ℕ, CompatibleRingLift V (d.prod fun s e => a s ^ e) := fun d => compatible_lift_iff_mem_range.2 (prod_mem fun i _ => pow_mem (compatible_lift_iff_mem_range.1 (h i)) _)
  refine ⟨fun f μ => ?_, fun f μ => ?_⟩ <;> rw [coeff_subst s]
  · exact finsum_induction (· ∈ V) (zero_mem _) (fun _ _ => add_mem) fun d => mul_mem (f d) (k d μ)
  · exact finsum_induction (V.valuation · < 1) (by simp) (fun _ _ => V.valuation.map_add_lt) fun d => small (f d) (k d μ)
end

variable {T : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : FiniteRelationWitnesses m} {x : T.X}
theorem pderiv_const_add_var {σ R : Type} [CommRing R] [DecidableEq σ] (i b : σ) (a : R) :
    pderiv i (C a + X b : MvPowerSeries σ R) = if b = i then 1 else 0 := by
  obtain rfl | n := eq_or_ne b i
  · simp
  · first | simp [n, n.symm] | simp [n, pderiv_X_of_ne n] | simp [n, pderiv_X_of_ne n.symm]
theorem period_jacobian_relation {L ι : Type} [Field L] {O : ValuationSubring L} {s : Finset ι} {a b : ι → L} (h : ∀ i, a i ∈ O ∧ b i ∈ O)
    (e : O.valuation (∑ i ∈ s, a i * b i) = 1) : ∃ i ∈ s, O.valuation (b i) = 1 := by_contra fun n =>
  (O.valuation.map_sum_lt one_ne_zero fun i k => mul_comm (b i) _ ▸ small (valuation_eval_var_lt_one (h i).2 fun z => n ⟨i, k, z⟩) (h i).1).ne e
theorem exists_chart_for_parameter_fiber (G : PairedRepresentationBounds m V p) {L : Type} [Field L] (ψ : m.A V ⊤ →+* L) {O : ValuationSubring L} (h : ∀ a, ψ a ∈ O) :
    (∀ c ∈ m.χ, O.valuation (ψ ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩) = 1 → ∃ I, O.valuation (ψ ⟨_, transfer_derivation_mem G c I⟩) = 1) ∧
    ∀ i, m.theta_family_condition V → O.valuation (ψ (projective_filtration_family m V i)) = 1 → ∃ c ∈ m.χ, O.valuation (ψ ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩) = 1 := by
  refine ⟨fun c hc e => ?_, fun i k e => ?_⟩
  · obtain ⟨K, π, s, -, g⟩ := G.2
    obtain ⟨N, a, q⟩ := g.gen.2 c hc
    obtain ⟨I, -, u⟩ := period_jacobian_relation (s := .univ) (a := fun I => ψ ⟨_, m.subspace_le_top_image (a I).2⟩)
      (b := fun I => ψ ⟨_, mul_mem (m.coordinate_mem_of_irreducible_chart V (I 0)) (relation_mem_top_algebra G I)⟩) (fun _ => ⟨h _, h _⟩) (by
        simp only [← map_mul, ← map_sum]
        exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa using q.symm)))).trans
          (show O.valuation (ψ (⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩ ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))
    exact ⟨I, (congrArg O.valuation (map_mul ψ ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩ ⟨_, mul_mem (m.coordinate_mem_of_irreducible_chart V (I 0)) (relation_mem_top_algebra G I)⟩)).trans (by
      rw [map_mul, e, u, mul_one])⟩
  · obtain ⟨N, a, q⟩ := k i
    exact period_jacobian_relation (a := fun c => ψ (a c)) (fun _ => ⟨h _, h _⟩) (by
      simp only [← map_mul, ← map_sum]
      exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa [projective_filtration_family] using q.symm)))).trans
        (show O.valuation (ψ (projective_filtration_family m V i ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))

theorem eva_108 (h : V.valuation (T.ev x (transfer_derivation_bounds m c I)) = 1) : T.ev x (transfer_derivation_bounds m c I) ≠ 0 ∧ transfer_derivation_bounds m c I ≠ 0 :=
  ⟨(is_unit_at_iff_valuation_eq_one.1 h).1, fun e => (is_unit_at_iff_valuation_eq_one.1 h).1 (by rw [e, map_zero])⟩

theorem eval_mul_transformed_coeff (G : PairedRepresentationBounds m V p) (hc : c ∈ m.χ) (h : T.ev x (transfer_derivation_bounds m c I) ≠ 0) {Θ τ} (t : EvenAutomorphicFunctionConditions m V c I Θ) (k : relation_witness_compatible m x I τ) (f : T.R) (a) (h' g : T.R)
    (e : T.ι h' * coeff a (Θ (T.ι f)) = T.ι g) : T.ev x h' * coeff a (τ f) = T.ev x g := by
  obtain ⟨τ', k', q⟩ := t.ev x h
  rw [power_series_lift_comparison G hc h τ τ' k.1 k'.1 fun b => (k.2 b).trans (k'.2 b).symm]
  exact q f a h' g e

theorem inj (ge : product_locus_dimension_bound_1) : ratio_data_of_finite_fiber_images := by
  intro T m V p G x
  refine ⟨fun h => ?_, fun I τ ⟨h, ⟨c, hc, u⟩, t⟩ => ?_⟩
  · obtain ⟨c, hc, u⟩ := h.2
    obtain ⟨I, u⟩ := (exists_chart_for_parameter_fiber G ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) fun a => m.eval_mem_of_generators_mem_1 h.1 a a.2).1 c hc u
    obtain ⟨Θ, t⟩ := exists_rational_intertwiner_of_weight_vanishing T m V p G c hc I (eva_108 u).2
    exact ⟨I, (t.ev x (eva_108 u).1).imp fun τ a => ⟨h, ⟨c, hc, u⟩, a.1⟩⟩
  obtain ⟨Θ, θ⟩ := exists_rational_intertwiner_of_weight_vanishing T m V p G c hc I (eva_108 u).2
  have compatible_lift_of_unit_eval : ∀ a : m.A V ⊤, CompatibleRingLift V (τ a.1) := fun a μ => by
    obtain ⟨N, g, e, b⟩ := θ.reg a μ
    have := congrArg V.valuation (eval_mul_transformed_coeff G hc (eva_108 u).1 θ t _ _ _ _ e)
    rw [map_mul, map_pow, map_pow, u, one_pow, one_mul] at this
    exact (V.valuation_le_one_iff _).1 (this ▸ diagonal_exponent_le_add_one (m.eval_mem_of_generators_mem_1 h.1 g (b a.2)))
  let ρ := (reduce_power_series V).comp (((τ : T.R →+* ZeroFreePolydisc T ℂ).comp (m.A V ⊤).subtype).codRestrict _ fun a => compatible_lift_iff_mem_range.1 (compatible_lift_of_unit_eval a))
  have e : ∀ a, WeightedIrreducibilityBounds V (τ a.1) ↔ ρ a = 0 := fun a => smod_iff_pow_dvd_sub ⟨_, compatible_lift_iff_mem_range.1 (compatible_lift_of_unit_eval a)⟩
  have sp : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ RingHom.ker ρ := Ideal.span_le.2 fun a ⟨b, l, q⟩ => (e a).1 fun μ => by
    classical
    rw [q, AlgHom.commutes, algebraic_number_map_eq_constant, coeff_C]
    split_ifs
    exacts [l, by simp]
  have i := IsFractionRing.injective (ZeroFreePolydisc T (ResidueField V)) (FractionRing (ZeroFreePolydisc T (ResidueField V)))
  refine fun a => ⟨compatible_lift_of_unit_eval a, (e a).trans ⟨fun z => ge T m V p G _ ((algebraMap _ (FractionRing (ZeroFreePolydisc T (ResidueField V)))).comp ρ)
    (projective_filtration_family m V ∘ I) I (fun _ => rfl)
    (fun a b => (congrArg _ (sp b)).trans (map_zero _)) (fun P q μ => ?_) a ((congrArg _ z).trans (map_zero _)), fun b => sp b⟩⟩
  obtain ⟨hp, K, π, s, -, g⟩ := G
  have := Fact.mk hp
  have := submodule_bound_of_compatible_valuations hp g.derivation_of_leibniz_1.1
  let χ := MvPolynomial.eval₂Hom ((C (σ := Fin (T.n + 1))).comp (ZMod.castHom dvd_rfl (ResidueField V))) fun b => ρ (projective_filtration_family m V (I b))
  have y : ∀ b, ρ (projective_filtration_family m V (I b)) = C (residue V ⟨_, h.1 (I b)⟩) + X b := fun b =>
    (congrArg (reduce_power_series V) (Subtype.ext ((t.2 b).trans (by simp)))).trans ((residue_series_map (C ⟨_, h.1 (I b)⟩ + X b)).trans (by simp))
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      have : χ (MvPolynomial.pderiv j (.X l)) = pderiv j (χ (.X l)) := by
        rw [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite χ, map_one, map_zero, MvPolynomial.eval₂Hom_X', y, pderiv_const_add_var]
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a, this]
  have := MvPolynomial.ext_iff.1 (eq_zero_of_mem_stable_ideal (RingHom.ker χ) ⟨RingHom.ker_ne_top χ, fun h => mul_eq_zero.1
    ((map_mul χ _ _).symm.trans h)⟩ (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun
      (f := χ.comp (MvPolynomial.map _)) (g := ρ.comp (MvPolynomial.aeval (projective_filtration_family m V ∘ I)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) (i (q.trans (map_zero _).symm)))) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

theorem exists_valuation_extension_adjoin {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} (h : ReductionCompatible r) (b : κ) : ∃ a a', r a' ≠ 0 ∧ b * r a' = r a := by
  obtain ⟨a, a', rfl⟩ := h.2 b
  by_cases z : r a' = 0
  · exact ⟨0, 1, by simp, by simp [z]⟩
  · exact ⟨a, a', z, div_mul_cancel₀ _ z⟩

theorem value_direct_sum_ge_log_card (G : PairedRepresentationBounds m' V p) {s g Φ I' τ'} {τ : T.R →ₐ[Alg_100] ZeroFreePolydisc T ℂ} (b : Int_100 s g Φ) (t : ∀ f, constantCoeff (τ f) = T.ev x f)
    (k : valuation_relation_condition m' V (s • g • x) I' τ') (h : ∀ j, CompatibleRingLift V (τ (Φ (m'.z j)))) (f : T.R) :
    (CompatibleRingLift V (τ' f) → CompatibleRingLift V (τ (Φ f))) ∧ (WeightedIrreducibilityBounds V (τ' f) → WeightedIrreducibilityBounds V (τ (Φ f))) := by
  obtain ⟨k, ⟨c, hc, u⟩, t'⟩ := k
  have e : ∀ f, constantCoeff (τ (Φ f)) = T.ev (s • g • x) f := fun f => (t _).trans (b x f)
  rw [show τ (Φ f) = _ from fg_adjoin_and_is_transcendence_basis T m' V p G c hc _ I' τ' (eva_108 u).1 t' _ (τ.comp Φ) e f]
  exact subst_preserves_irreducibility_bounds (hasSubst_of_constantCoeff_zero fun j => by simp [e]) fun j => compatible_ring_lift_subst (h _) (compatible_ring_lift_const (k.1 _))

theorem power_series_map_of_derivations (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) : general_type_finite_sup_condition := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' m'' h_arg_14523 _ r'' s g Φ φ x I τ Φ' φ' I' τ' b k c k' c' a''
  have ch := value_direct_sum_ge_log_card G' b k.2.2.1 k' fun j => (c (projective_filtration_family m' V j)).1
  have i := (weighted_polynomial_degree T m V p G x).2 I τ k
  have u := (ch _).1 (c' a'').1
  refine ⟨u, fun a b e => ?_⟩
  obtain ⟨a₁, b₁, z₁, e₁⟩ := exists_valuation_extension_adjoin R' (φ' (r'' a''))
  obtain ⟨a₂, d, z₂, e₂⟩ := exists_valuation_extension_adjoin R (φ (r' a₁))
  obtain ⟨b₂, d', z₃, e₃⟩ := exists_valuation_extension_adjoin R (φ (r' b₁))
  have s0 := (i (a₂ * b * d' - a * b₂ * d)).2.2 ((R.1 _).1 (by
    simp only [map_sub, map_mul, ← e₂, ← e₃, ← e₁, ← e, RingHom.comp_apply]; ring))
  refine ((weighted_irreducibility_mul_iff (i (b₂ * d)).1 (by rw [map_sub, map_mul]; exact compatible_ring_lift_subst (compatible_ring_lift_mul u (i b).1) (i a).1)).1 ?_).resolve_left
    fun z => mul_ne_zero (e₃ ▸ mul_ne_zero ((map_ne_zero φ).2 z₁) z₃) z₂ ((map_mul r _ _).symm.trans ((R.1 _).2 ((i _).2.1 z)))
  convert jacobian_criterion_add (weighted_bounds_subst (jacobian_criterion_add (weighted_bounds_mul ((ch _).2 ((c' a'').2 _ _ e₁)) (i (d * d' * b)).1) (weighted_bounds_mul ((c a₁).2 _ _ e₂) (i (d' * b)).1))
    (weighted_bounds_mul ((c b₁).2 _ _ e₃) (compatible_ring_lift_mul u (i (d * b)).1))) s0 using 1
  simp only [map_sub, map_mul, Subring.coe_mul, AddSubgroupClass.coe_sub, AlgEquiv.trans_apply]
  ring

end finite_scale_index.IntegralValuations.P
