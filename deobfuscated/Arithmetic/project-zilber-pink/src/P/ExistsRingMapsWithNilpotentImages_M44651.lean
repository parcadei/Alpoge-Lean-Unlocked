import P.DifferentialHeightData_M88368
import P.FgAdjoinAndIsTranscendenceBasis_M04252
import P.NormalizedCoeffAutomorphism_M49642
import P.SiegelZilberPinkHeightBound_M91952
import P.HeightBoundReduction_M84747
import P.FgAdjoinAndIsTranscendenceBasis_M10022

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}

theorem arithmetic_function_family_of_intertwining (h : Ari_100 m A) : m.Ari_100 A := ⟨h.1, h.2.1, h.2.2⟩
theorem eigenvalue_valuation_eq_of_integral_left_mul (h : m.Ari_100 A) : Ari_100 m A := ⟨h.op, h.le, h.isi_100⟩
theorem mem_span_of_mem_bounded {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ T.exists_base_coordinates_of_galois_stable_line B) : f ∈ T.exists_base_coordinates_of_galois_stable_line A := fun g k => a g (h k)
theorem weighted_log_prime_bound {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ m.B V B) : f ∈ m.B V A := m.sum_smul_div_pow_mem.2 ((m.sum_smul_div_pow_mem.1 a).imp_left (mem_span_of_mem_bounded h))
theorem exists_translate_of_agree (l : m.Ari_100 A) {B : Subgroup T.G} (le : B ≤ m.Γ) {k : Type} [CommRing k] [IsDomain k] (φ ψ : m.B V A →+* k)
    (h : ∀ b : m.B V A, b.1 ∈ T.exists_base_coordinates_of_galois_stable_line B → ψ b = φ b) : ∃ g, ∃ a : g ∈ B, ∀ b, ψ b = φ ⟨_, l.trace_span_of_paired_scalars V (le a) b.2⟩ := by
  letI := l.rel_index_bound_and_finite_cover; letI := l.arithmeticAction_1 V; haveI := m.lie_germ_compatible l.op; haveI := l.isi_100
  obtain ⟨⟨_, g, a, rfl⟩, e⟩ := dist_le_of_observable_family_close.T.conj (G := (B.subgroupOf m.Γ).map (QuotientGroup.mk' (A.subgroupOf m.Γ))) (.id _) φ ψ
    (by rintro _ rfl; simp) fun b k => ⟨b, rfl, h b fun g a => congrArg Subtype.val (k ⟨_, ⟨g, le a⟩, a, rfl⟩)⟩
  exact ⟨g, a, e⟩
theorem analytic_polynomial_bound_condition_holds : analytic_polynomial_bound_condition_1 := fun T m A o => ⟨fun L _ _ a b B le h => by
  obtain ⟨A', i, l⟩ := m.monomial_circuit_antitone o
  obtain ⟨g, r, e⟩ := exists_translate_of_agree (V := ⊤) l le (b.comp (Subring.subtype _)) (a.comp (Subring.subtype _)) fun f => h f.1
  exact ⟨g, r, fun f k => e ⟨f, mem_top_algebra (mem_span_of_mem_bounded i k)⟩⟩, fun a ⟨c, k, n⟩ => by
  obtain ⟨x, e⟩ := m.specialize_of_kernel_inclusion (ThetaLevelHypotheses (A ⊓ m.Γ)).val (a.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg a z).trans (map_zero a)) (fun i => ⟨_, fun g r => m.mem_subgroup_space_of_mem_top i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.auxiliary_bound_of_tangent_identity a.toRingHom).1 n⟩
  exact ⟨x, fun f r => e ⟨f, mem_span_of_mem_bounded inf_le_left r⟩⟩⟩
theorem exists_nonvanishing_derivation_evaluation (h : valuation_relation_condition m V x I τ) : ∃ c ∈ m.χ, T.ev x (transfer_derivation_bounds m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem constant_coeff_specialization (G : PairedRepresentationBounds m V p) {c} (hc : c ∈ m.χ) (h : T.ev x (transfer_derivation_bounds m c I) ≠ 0) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : Type}
    (τ τ' : T.R →ₐ[Alg_100] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f)
    (a' : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, constantCoeff (τ' f) = T.ev x f) (e : ∀ b, τ' (m.z (I b)) = τ (m.z (I b))) : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, τ' f = τ f := by
  let := Module.compHom ℂ ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype)
  have b' : ∀ f : m.A V ⊤, constantCoeff (τ' f) = T.ev x f := fun f => a' _ (mem_span_of_mem_bounded le (m.mem_of_mem_function_space f.2))
  have k : ∀ μ (f : m.A V ⊤), coeff μ (τ f - τ' f) = 0 := fun μ => by
    induction μ using WellFoundedLT.induction with
    | ind μ ih =>
      have z : ∀ f : m.A V ⊤, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, b', sub_self]
      obtain rfl | mu_ne_zero := eq_or_ne μ 0
      · exact z
      intro f
      obtain ⟨N, q⟩ := (relation_term_value T m V p G c hc I ℂ).2 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
        rw [Subring.coe_add, map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
          have evr_100 := coeff_mul_sub_extremes_mem ⊥ (τ f) (τ g - τ' g) mu_ne_zero fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          have blm_100 := coeff_mul_sub_extremes_mem ⊥ (τ' g) (τ f - τ' f) mu_ne_zero fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at evr_100 blm_100
          change coeff μ (τ (f.1 * g.1) - τ' (f.1 * g.1)) = T.ev x f * coeff μ _ + T.ev x g * coeff μ _
          rw [← a, ← b', ← evr_100, ← blm_100, ← map_add, map_mul, map_mul]
          exact congrArg _ (by ring)) (by
            rintro ⟨_, r⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩)
            exacts [by simp, by simp [e]]) f ⟨_, transfer_derivation_mem G c I⟩ rfl
      exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
  obtain ⟨g, r, q⟩ := (analytic_polynomial_bound_condition_holds T m A o).1 _ (τ').toRingHom (τ).toRingHom _ le_rfl fun f s => Algebra.adjoin_le
    (S := AlgHom.equalizer τ' τ) (Set.range_subset_iff.2 fun i => (sub_eq_zero.1 (MvPowerSeries.ext fun μ => k μ ⟨_, m.coordinate_mem_of_irreducible_chart V i⟩)).symm)
    ((m.full f).1 s)
  have i := A.inv_mem_iff.1 (m.mem_of_fixed_evaluations (x := x) o le (inv_mem r) fun f s => by
    rw [← eval_action, ← a, ← a' f s]; exact (congrArg constantCoeff (q f s)).symm)
  exact fun f s => (q f s).trans (congrArg τ (s g i))
theorem intermediate_field_continuous : intermediate_field_continuity_condition_3 := fun _ _ _ _ G _ _ _ τ o le h τ' a e => let ⟨_, k, n⟩ := exists_nonvanishing_derivation_evaluation h; constant_coeff_specialization G k n o le τ τ' h.2.2.1 a e
theorem exists_algebraic_conjugate_lift {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R} (h : ∀ (a : Alg_100) x, T.ev x (Ψ (algebraMap Alg_100 _ a)) = σ a) (a : Alg_100) :
    ∃ b : Alg_100, b.1 = σ a ∧ Ψ (algebraMap Alg_100 _ a) = algebraMap Alg_100 _ b :=
  ⟨⟨σ a, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 a.2).algHom (σ : ℂ →+* ℂ).toRatAlgHom)⟩, rfl,
    eq_of_agree_on_eigenvectors fun x => by rw [h, AlgHom.commutes]; rfl⟩
theorem definable_forall {σ : Type} (a : Alg_100) : algebraMap Alg_100 (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem exists_ring_maps_with_nilpotent_images (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R}
    (h : ∀ (a : Alg_100) x, T.ev x (Ψ (algebraMap Alg_100 _ a)) = σ a) (z : ∀ i, Ψ (m.z i) = m.z i) (v : T.orbit_approximation σ Ψ A x x) :
    ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f) := fun f r => by
  have := intermediate_field_continuous T m V p G A x I τ o le c ⟨(map (σ.symm : ℂ →+* ℂ)).comp ((τ).toRingHom.comp Ψ.toRingHom), fun a => by
      obtain ⟨b, e, e'⟩ := exists_algebraic_conjugate_lift h a
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (algebraMap Alg_100 _ a))) = _
      rw [e', AlgHom.commutes, definable_forall, definable_forall, map_C, e]
      exact congrArg C (σ.symm_apply_apply _)⟩
    (fun f r => show σ.symm (constantCoeff (τ (Ψ f))) = _ by rw [c.2.2.1, v f r, σ.symm_apply_apply]) (fun b => by
      have := v _ (mem_span_of_mem_bounded le (m.mem_subgroup_space_of_mem_top (I b)))
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (m.z (I b)))) = _
      rw [z] at this ⊢
      rw [c.2.2.2, map_add, map_C, map_X]
      exact congrArg (C · + _) (σ.symm_apply_eq.2 this)) f r
  rw [← this]
  exact MvPowerSeries.ext fun μ => (σ.apply_symm_apply _).symm
theorem coeff_mem_algebraic_numbers (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (r : m.cartier_image_condition Alg_100 x) (f : T.R) (a) : coeff a (τ f) ∈ Alg_100 := by
  obtain ⟨A, l, h⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun _ : Unit => f
  refine SiegelGeometry.CompatibleRealComplexCoordinates.nor_100 (SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1) (K := Alg_100.toSubfield)
    ((Algebraic.countable ℚ ℂ).mono fun a => mem_algebraicClosure_iff.1).to_subtype fun σ k => ?_
  exact (congrArg (coeff a) (exists_ring_maps_with_nilpotent_images G c l.op l.le (σ := σ) (Ψ := .refl _) (fun a x => ((T.ev x).commutes a).trans (k _ a.2).symm)
    (fun _ => rfl) (fun f _ => (k _ (mem_algebraicClosure_iff.2 (is_algebraic_eval_of_cartier_image r f))).symm) f (h ()))).symm
theorem valuation_intermediate_field_1 : valued_extension_condition_9 := fun _ _ _ _ G _ _ _ c => ⟨coeff_mem_algebraic_numbers G c, fun _ _ _ o le s => exists_ring_maps_with_nilpotent_images G c o le s.1⟩
theorem recursive_weight_coeff_sum (f : T.R) : f = ∑ j ∈ Finset.range ((T.recursive_weight_bound f).natDegree + 1), (T.recursive_weight_bound f).coeff j :=
  (weight_polynomial_eval_one f).symm.trans (by simp [Polynomial.eval_eq_sum_range])
theorem integral_finset_condition : intermediate_field_valuation_condition_2 := fun _ m _ _ ⟨_, _, _, _, _, h⟩ => ⟨le_antisymm (fun _ a => h.exi_104 (m.sum_smul_div_pow_mem.1 a).1 (m.sum_smul_div_pow_mem.1 a).2) (m.top_bound_le_subgroup_bound le_rfl),
  fun _ f => ⟨m.sum_smul_div_pow_mem, fun a => ⟨_, _, fun j => ⟨recursive_coeff_mem_1 f j, coeff_recursive_weight_mem a j⟩, recursive_weight_coeff_sum f⟩⟩⟩
theorem exists_finite_dimensional_coordinate_algebra : number_field_minpoly_condition_3 := by
  intro T m E f fin h
  haveI := fin.to_subtype
  obtain ⟨A, l, k⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun o : Option E => o.elim f (·.1)
  haveI : CharZero T.Ω := charZero_of_injective_ringHom local_inclusion_injective
  have a : ∀ b ∈ m.A ⊤ ⊤, T.ι b ∈ AffineLieMorphism T ⊤ (.range m.z ∪ E) := m.generated_subring_le (S := (AffineLieMorphism T ⊤ _).toSubring.comap T.ι)
    (fun c _ => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) fun i => Subfield.subset_closure ⟨_, .inr (.inl ⟨i, rfl⟩), rfl⟩
  have b : ∀ e ∈ E, T.ι e ∈ AffineLieMorphism T ⊤ (.range m.z ∪ E) := fun e r => Subfield.subset_closure ⟨_, .inr (.inr r), rfl⟩
  generalize AffineLieMorphism T ⊤ (.range m.z ∪ E) = L at a b ⊢
  have i : ∀ f, IsAlgebraic L (T.ι f) := fun f => IsIntegral.isAlgebraic ((SiegelGeometry.scalar_extension_condition_1.is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap L T.Ω)).2 fun O c =>
    m.mem_valuation_subring_of_is_integral T.ι O (fun y r => c ⟨_, a y r⟩) (m.is_integral_over_top f))
  haveI : Algebra.IsAlgebraic L T.Ω := ⟨fun y => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    exact div_eq_mul_inv (T.ι u) _ ▸ (i u).mul (i v).inv⟩
  haveI : IsAlgClosure L (AlgebraicClosure T.Ω) := ⟨inferInstance, Algebra.IsAlgebraic.trans L T.Ω _⟩
  let j := algebraMap T.Ω (AlgebraicClosure T.Ω)
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (j (T.ι f))).2 fun s => by
    obtain ⟨g, r, q⟩ := (analytic_polynomial_bound_condition_holds T m A l.op).1 _ (s.toRingEquiv.toRingHom.comp (j.comp T.ι)) (j.comp T.ι) _ le_rfl fun y r =>
      s.commutes ⟨_, a y (m.lie_span_eq_top r)⟩
    exact (q f (k none)).trans (congrArg _ (h g r fun e t => local_inclusion_injective (j.injective ((q e (k (some ⟨e, t⟩))).symm.trans (s.commutes ⟨_, b e t⟩)))))
  exact (j.injective e : y.1 = _) ▸ y.2

end finite_scale_index.ValuationLinearAlgebra.P
