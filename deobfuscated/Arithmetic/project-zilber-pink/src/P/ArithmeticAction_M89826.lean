import P.WittCoordinateLift_M30652
import P.ExistsAlgClosedValuationExtension_M61630
import P.ScaledBallMeanLeIntegral_M94096

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open Polynomial finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {f : T.R} {g : T.G} {j : ℕ} {A : Subgroup T.G}

instance : CharZero T.R := charZero_of_injective_algebraMap (algebraMap Alg_100 T.R).injective
theorem local_inclusion_injective : Function.Injective T.ι := IsFractionRing.injective _ _
instance : CharZero T.Ω := charZero_of_injective_algebraMap (R := T.R) local_inclusion_injective
instance : IsAlgClosed Alg_100 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem exists_complex_algebra_embedding (L : Type) [Field L] [Algebra Alg_100 L] [Algebra.IsIntegral Alg_100 L] : Nonempty (L →ₐ[Alg_100] ℂ) := ⟨IsAlgClosed.lift⟩
theorem hypersurface_adjoint_relation (h : ∀ x, T.ev x f = 0) : f = 0 := by_contra fun n =>
  (T.ind {f} (LinearIndepOn.singleton n)).ne_zero rfl (funext h)
theorem eq_of_agree_on_eigenvectors {f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := sub_eq_zero.1 (hypersurface_adjoint_relation fun x => by rw [map_sub, h, sub_self])
theorem eval_action (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by rw [← T.eval_smul_transform g f (g⁻¹ • x), smul_inv_smul]
theorem rho_mul_apply (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem action_inv_apply (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← rho_mul_apply, mul_inv_cancel, map_one]; rfl
theorem ext_apply_inclusion (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem ideal_tuple_condition_action (h : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (T.ρ g f) := fun s x => by simp only [eval_action, T.adjoint_commutator_estimate]; exact h s _
theorem total_degree_mul_le_of_add_le {f' : T.R} {j' : ℕ} (h : T.ideal_tuple_condition j f) (h' : T.ideal_tuple_condition j' f') : T.ideal_tuple_condition (j + j') (f * f') := fun s x => by
  simp only [map_mul, h s x, h' s x]; ring
theorem total_degree_pow_le_of_mul_le (h : T.ideal_tuple_condition j f) (n : ℕ) : T.ideal_tuple_condition (j * n) (f ^ n) := fun s x => by simp only [map_pow, h s x]; ring
theorem algebra_map_mem_level_zero (c : Alg_100) : T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R c) := fun s x => by simp
theorem scheme_point_criterion_of_finite_type {P Q : T.R[X]} (h : ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = Q.eval₂ (T.ev x : T.R →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => eq_of_agree_on_eigenvectors fun x => by
    have := eq_of_infinite_eval_eq (P.map (T.ev x : T.R →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((h x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this
theorem eval_scalar_action (T : CompatibleLevelOperators) : ∃ γ : T.R →ₐ[Alg_100] T.R[X], ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := by
  have : ∀ f, ∃ P : T.R[X], ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.transfer_invariant_valuation_predicate f
    exact ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => by
      simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl⟩
  choose γ e using this
  exact ⟨⟨⟨⟨⟨γ, scheme_point_criterion_of_finite_type fun x s => by simp [e]⟩, fun a b => scheme_point_criterion_of_finite_type fun x s => by simp [e]⟩, scheme_point_criterion_of_finite_type fun x s => by simp [e],
    fun a b => scheme_point_criterion_of_finite_type fun x s => by simp [e]⟩, fun c => scheme_point_criterion_of_finite_type fun x s => by simp [e]⟩, e⟩
def recursive_weight_bound (T : CompatibleLevelOperators) : T.R →ₐ[Alg_100] T.R[X] := (eval_scalar_action T).choose
theorem eval_weight_polynomial (f : T.R) (x : T.X) (s : ℂˣ) : (T.recursive_weight_bound f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := (eval_scalar_action T).choose_spec f x s
theorem weight_eq_monomial (h : T.ideal_tuple_condition j f) : T.recursive_weight_bound f = monomial j f := scheme_point_criterion_of_finite_type fun x s => by
  rw [eval_weight_polynomial, eval₂_monomial, mul_comm]; exact h s x
theorem weight_polynomial_eval_one (f : T.R) : (T.recursive_weight_bound f).eval 1 = f := eq_of_agree_on_eigenvectors fun x => by
  simpa using (eval₂_at_one (T.ev x : T.R →+* ℂ)).symm.trans (eval_weight_polynomial f x 1)
theorem recursive_weight_bound_map (Φ : T.R →+* T.R) (h : ∀ j f, T.ideal_tuple_condition j f → T.ideal_tuple_condition j (Φ f)) (f : T.R) : T.recursive_weight_bound (Φ f) = (T.recursive_weight_bound f).map Φ := by
  obtain ⟨N, g, a, rfl⟩ := T.transfer_invariant_valuation_predicate f
  simp only [map_sum, Polynomial.map_sum, fun j => weight_eq_monomial (a j), fun j => weight_eq_monomial (h j _ (a j)), map_monomial]
theorem recursive_coeff_mem_1 (f : T.R) (j : ℕ) : T.ideal_tuple_condition j ((T.recursive_weight_bound f).coeff j) := by
  obtain ⟨N, g, a, rfl⟩ := T.transfer_invariant_valuation_predicate f
  simp only [map_sum, fun j => weight_eq_monomial (a j), finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs
  exacts [a j, fun s x => by simp]
theorem recursive_coeff_mem_2 (h : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (j : ℕ) : (T.recursive_weight_bound f).coeff j ∈ T.exists_base_coordinates_of_galois_stable_line A := fun g m =>
  (coeff_map (T.ρ g : T.R →+* T.R) j).symm.trans (by rw [← recursive_weight_bound_map _ fun _ _ => ideal_tuple_condition_action]; exact congrArg (fun a => (T.recursive_weight_bound a).coeff j) (h g m))
def ThetaLevelHypotheses (A : Subgroup T.G) : Subalgebra Alg_100 T.R where
  carrier := T.exists_base_coordinates_of_galois_stable_line A
  mul_mem' a b g m := by rw [map_mul, a g m, b g m]
  add_mem' a b g m := by rw [map_add, a g m, b g m]
  algebraMap_mem' c g _ := (T.ρ g).commutes c

namespace PadicComplexRealization
variable (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ}
theorem mem_subgroup_space_of_mem_top (i : m.κ) : m.z i ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem coordinate_mem_of_irreducible_chart (i : m.κ) : m.z i ∈ m.A V K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem truncated_cubic_coefficient_le : T.algebraic_relation_of_cofinite_specializations V K ≤ m.A V K := fun _ h => Subring.subset_closure (.inl h)
theorem mem_submonoid_of_conjugate_period_lattice (c : m.κ →₀ ℕ) : m.compare_compatible_matrix_images c ∈ m.A V K := prod_mem fun i _ => pow_mem (m.coordinate_mem_of_irreducible_chart V i) _
variable {V}
theorem derivation_variable_mem_supported {c : Alg_100} (h : (c : ℂ) ∈ V) : algebraMap Alg_100 T.R c ∈ m.A V ⊤ := m.truncated_cubic_coefficient_le V ⟨c, ⟨h, trivial⟩, rfl⟩
theorem generated_subring_le {S : Subring T.R} (c : ∀ c : Alg_100, (c : ℂ) ∈ V → algebraMap Alg_100 T.R c ∈ S) (z : ∀ i, m.z i ∈ S) : m.A V K ≤ S :=
  Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
theorem subspace_le_top_image : m.A V K ≤ m.A V ⊤ := m.generated_subring_le (fun _ => m.derivation_variable_mem_supported) (m.coordinate_mem_of_irreducible_chart V)
theorem mem_of_mem_function_space (h : f ∈ m.A V K) : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ :=
  m.generated_subring_le (S := (ThetaLevelHypotheses m.Γ).toSubring) (fun c _ => (ThetaLevelHypotheses m.Γ).algebraMap_mem c) m.mem_subgroup_space_of_mem_top h
theorem sum_smul_div_pow_mem : f ∈ m.B V A ↔ f ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ IsIntegral (m.A V ⊤) f :=
  ⟨fun h => (Subring.closure_le (t := (ThetaLevelHypotheses A).toSubring ⊓ (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ => id) h,
    fun h => Subring.subset_closure h⟩
theorem top_bound_le_subgroup_bound (l : A ≤ m.Γ) : m.A V ⊤ ≤ m.B V A := fun f h =>
  m.sum_smul_div_pow_mem.2 ⟨fun g a => m.mem_of_mem_function_space h g (l a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem mem_valuation_subring_of_is_integral {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (h : ∀ a ∈ m.A V K, ψ a ∈ O)
    (i : IsIntegral (m.A V K) f) : ψ f ∈ O :=
  mem_valuation_subring_of_is_integral_1 (R := O) (i.map_of_comp_eq ((ψ.comp (m.A V K).subtype).codRestrict O fun a => h a a.2) ψ rfl) O fun a => a.2
theorem eval_mem_of_generators_mem_1 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∀ a ∈ m.A V K, T.ev x a ∈ V :=
  m.generated_subring_le (S := V.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c a => show T.ev x _ ∈ V by rw [AlgHom.commutes]; exact a) h
theorem integral_elem_map {m' : T.PadicComplexRealization} (Φ : T.R →+* T.R) (h : ∀ a ∈ m.A V K, IsIntegral (m'.A V K) (Φ a)) (i : IsIntegral (m.A V K) f) :
    IsIntegral (m'.A V K) (Φ f) := isIntegral_trans (A := integralClosure (m'.A V K) T.R) _
  (i.map_of_comp_eq ((Φ.comp (m.A V K).subtype).codRestrict (integralClosure (m'.A V K) T.R) fun a => h a a.2) Φ rfl)
theorem is_integral_group_action (a : g ∈ m.Γ) (i : IsIntegral (m.A V K) f) : IsIntegral (m.A V K) (T.ρ g f) :=
  i.map_of_comp_eq (.id _) (T.ρ g : T.R →+* T.R) (RingHom.ext fun b => (m.mem_of_mem_function_space b.2 g a).symm)
theorem weight_coefficient_mem_algebra (h : f ∈ m.A V ⊤) (j : ℕ) : (T.recursive_weight_bound f).coeff j ∈ m.A V ⊤ := by
  obtain ⟨P, e⟩ := m.generated_subring_le (S := (mapRingHom (m.A V ⊤).subtype).range.comap (T.recursive_weight_bound : T.R →+* T.R[X]))
    (fun c a => ⟨monomial 0 ⟨_, m.derivation_variable_mem_supported a⟩, (map_monomial _).trans (weight_eq_monomial (algebra_map_mem_level_zero c)).symm⟩)
    (fun i => ⟨monomial 1 ⟨_, m.coordinate_mem_of_irreducible_chart V i⟩, (map_monomial _).trans (weight_eq_monomial (m.map_zeta_ratio_inv_action i)).symm⟩) h
  exact (congrArg (coeff · j) e).symm.trans (coeff_map _ j) ▸ (P.coeff j).2
theorem monomial_degree_condition (c : m.κ →₀ ℕ) : T.ideal_tuple_condition c.degree (m.compare_compatible_matrix_images c) := fun s x => by
  simp only [compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow, fun i => m.map_zeta_ratio_inv_action i s x, mul_pow, pow_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]; rfl

structure Ari_100 (A : Subgroup T.G) : Prop where
  op : A ∈ T.Op
  le : A ≤ m.Γ
  isi_100 : (A.subgroupOf m.Γ).Normal
abbrev lie_germ_condition (A : Subgroup T.G) := m.Γ ⧸ A.subgroupOf m.Γ
theorem lie_germ_compatible (h : A ∈ T.Op) : Finite (m.lie_germ_condition A) :=
  haveI : (A.subgroupOf m.Γ).FiniteIndex := ⟨m.op.2 A h⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem inf_finite_iinf_mem_open {ι : Type} [Finite ι] (B : ι → Subgroup T.G) (h : ∀ i, B i ∈ T.Op) : m.Γ ⊓ ⨅ i, B i ∈ T.Op := by
  haveI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, m.Γ ⊓ s.inf B ∈ T.Op by simpa only [Finset.inf_univ_eq_iInf] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using m.op.1
  | cons i s _ a => rw [Finset.inf_cons, inf_left_comm]; exact (T.up _ (h i)).2.1 _ a
theorem monomial_circuit_antitone (h : A ∈ T.Op) : ∃ B ≤ A, m.Ari_100 B := by
  haveI := m.lie_germ_compatible h
  refine ⟨(A.subgroupOf m.Γ).normalCore.map m.Γ.subtype, ?_, (T.up _ (m.inf_finite_iinf_mem_open (fun q : m.lie_germ_condition A => A.map (MulAut.conj q.out.1).toMonoidHom)
    fun q => (T.up A h).2.2 _)).1 _ fun g a => ⟨⟨g, a.1⟩, fun b => ?_, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  · rintro _ ⟨g, a, rfl⟩; exact Subgroup.normalCore_le (A.subgroupOf m.Γ) a
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) b⁻¹
    obtain ⟨u, c, rfl⟩ := Subgroup.mem_iInf.1 a.2 (b⁻¹ : m.Γ)
    simpa [Subgroup.mem_subgroupOf, e, mul_assoc] using A.mul_mem t.2 (A.mul_mem c (A.inv_mem t.2))
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective]; infer_instance
theorem valuation_polynomial_estimate_of_field_hypotheses {ι : Type} [Finite ι] (f : ι → T.R) : ∃ A, m.Ari_100 A ∧ ∀ i, f i ∈ T.exists_base_coordinates_of_galois_stable_line A := by
  choose B a b using fun i => T.exists_finite_valuation_neighborhood (f i)
  obtain ⟨A, l, h⟩ := m.monomial_circuit_antitone (m.inf_finite_iinf_mem_open B a)
  exact ⟨A, h, fun i g k => b i g (Subgroup.mem_iInf.1 (l k).2 i)⟩
theorem norm (P : T.R[X]) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → m.Γ), (∃ i, P.map (T.ρ (g i) : T.R →+* T.R) = P) ∧
    ∀ n, (∏ i, P.map (T.ρ (g i) : T.R →+* T.R)).coeff n ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := by
  obtain ⟨A, l, h⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun n : P.support => P.coeff n
  haveI := m.lie_germ_compatible l.op
  haveI := Fintype.ofFinite (m.lie_germ_condition A)
  have o : ∀ g : m.Γ, P.map (T.ρ (g : m.lie_germ_condition A).out : T.R →+* T.R) = P.map (T.ρ g : T.R →+* T.R) := fun g => Polynomial.ext fun n => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) g
    by_cases c : n ∈ P.support
    · simp only [coeff_map, e]; exact (rho_mul_apply _ _ _).trans (congrArg _ (h ⟨n, c⟩ _ t.2))
    · simp only [coeff_map, notMem_support_iff.1 c, map_zero]
  refine ⟨m.lie_germ_condition A, inferInstance, Quotient.out, ⟨_, (o 1).trans (Polynomial.ext fun n => by simp)⟩, fun n g a =>
    (coeff_map (T.ρ g : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)⟩
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨g, a⟩ : m.Γ)) _ _ fun q => ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, o, Polynomial.map_map]
  exact congrArg P.map (RingHom.ext fun f => (rho_mul_apply _ _ f).symm)
theorem alg_hom_eq_of_separable_pow (f : T.R) : ∃ P : T.R[X], P.Monic ∧ P.eval f = 0 ∧ ∀ n, P.coeff n ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧
    ∀ S : Subring T.R, (∀ g ∈ m.Γ, T.ρ g f ∈ S) → P.coeff n ∈ S := by
  obtain ⟨ι, _, g, ⟨i, e⟩, h⟩ := m.norm (Polynomial.X - C f)
  refine ⟨_, monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C f).map _, ?_, fun n => ⟨h n, fun S k => ?_⟩⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e])]
  · have : (∏ i, (Polynomial.X - C (⟨_, k _ (g i).2⟩ : S))).map S.subtype = ∏ i, (Polynomial.X - C f).map (T.ρ (g i) : T.R →+* T.R) := by
      simp [Polynomial.map_prod]
    exact this ▸ coeff_map S.subtype n ▸ Subtype.property _
theorem lie_span_eq_top (h : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) : f ∈ m.A ⊤ ⊤ := by
  induction (m.full f).1 h using Algebra.adjoin_induction with
  | mem x a => exact Subring.subset_closure (.inr a)
  | algebraMap c => exact m.derivation_variable_mem_supported trivial
  | add a b i j p q => exact add_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
  | mul a b i j p q => exact mul_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
theorem is_integral_over_top (f : T.R) : IsIntegral (m.A ⊤ ⊤) f := let ⟨_, a, b, c⟩ := m.alg_hom_eq_of_separable_pow f; is_integral_of_monic_eval_eq_zero _ a (fun n => m.lie_span_eq_top (c n).1) b

variable {m} (l : m.Ari_100 A) (V)
include l
theorem Ari_100.trace_span_of_paired_scalars (a : g ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ g f ∈ m.B V A := m.sum_smul_div_pow_mem.2 ⟨fun t k => by
  have := (m.sum_smul_div_pow_mem.1 h).1 _ (l.isi_100.conj_mem' ⟨t, l.le k⟩ k ⟨g, a⟩)
  rw [← action_inv_apply g (T.ρ t _), ← rho_mul_apply g⁻¹, ← rho_mul_apply (g⁻¹ * t)]; exact congrArg _ this, m.is_integral_group_action a (m.sum_smul_div_pow_mem.1 h).2⟩
@[reducible] def Ari_100.rel_index_bound_and_finite_cover : Group (m.lie_germ_condition A) := haveI := l.isi_100; inferInstance
@[reducible] def Ari_100.arithmeticAction_1 : letI := l.rel_index_bound_and_finite_cover; MulSemiringAction (m.lie_germ_condition A) (m.B V A) :=
  haveI := l.isi_100
  .compHom _ (QuotientGroup.lift (A.subgroupOf m.Γ) (⟨⟨fun g => (T.ρ g : T.R →+* T.R).restrict _ _ fun _ => l.trace_span_of_paired_scalars V g.2,
    RingHom.ext fun f => Subtype.ext (by simp)⟩, fun g g' => RingHom.ext fun f => Subtype.ext (rho_mul_apply _ _ _)⟩ :
      m.Γ →* (m.B V A →+* m.B V A)) fun g a => RingHom.ext fun f => Subtype.ext ((m.sum_smul_div_pow_mem.1 f.2).1 _ a))
theorem Ari_100.exists_ring_model_of_galois_rat_func : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (q : m.Γ →* G),
    Function.Surjective q ∧ (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧
      ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.trace_span_of_paired_scalars V g.2 b.2⟩ :=
  haveI := l.isi_100; haveI := m.lie_germ_compatible l.op
  ⟨_, l.rel_index_bound_and_finite_cover, .ofFinite _, l.arithmeticAction_1 V, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff, rfl, fun _ _ => rfl⟩
theorem Ari_100.conj {S k : Type} [CommRing S] [CommRing k] [IsDomain k] (i : S →+* m.B V A) (φ : m.B V A →+* k) (ψ : S →+* k)
    (z : ∀ s, i s = 0 → ψ s = 0) (h : ∀ b : m.B V A, b.1 ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ → ∃ s, i s = b ∧ ψ s = φ b) :
    ∃ g, ∃ a : g ∈ m.Γ, ∀ s, ψ s = φ ⟨_, l.trace_span_of_paired_scalars V a (i s).2⟩ := by
  letI := l.rel_index_bound_and_finite_cover; letI := l.arithmeticAction_1 V; haveI := m.lie_germ_compatible l.op
  obtain ⟨q, e⟩ := dist_le_of_observable_family_close.T.conj (G := m.lie_germ_condition A) i φ ψ z fun b k => h b fun g a => congrArg Subtype.val (k (⟨g, a⟩ : m.Γ))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, g.2, e⟩
omit l
variable (m)
theorem specialize_of_kernel_inclusion {S : Type} [CommRing S] [Algebra Alg_100 S] (i : S →ₐ[Alg_100] T.R) (ψ : S →ₐ[Alg_100] ℂ) (o : A ∈ T.Op) (a : ∀ s, i s ∈ T.exists_base_coordinates_of_galois_stable_line A)
    (z : ∀ s, i s = 0 → ψ s = 0) (y : m.κ → S) (e : ∀ k, i (y k) = m.z k) (c : ∃ c ∈ m.χ, ∀ k ∈ c.support, ψ (y k) ≠ 0) :
    ∃ x, ∀ s, ψ s = T.ev x (i s) := by
  have e' : ∀ P, i (MvPolynomial.aeval y P) = MvPolynomial.aeval m.z P := fun P => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [e]
  obtain ⟨x, hx⟩ := (m.homogeneous_system_of_integral_extension fun k => ψ (y k)).2 ⟨c, fun P h => (MvPolynomial.comp_aeval_apply _ _ _).symm.trans (z _ ((e' P).trans h))⟩
  obtain ⟨B, b, l⟩ := m.monomial_circuit_antitone o
  obtain ⟨g, r, h⟩ := l.conj ⊤ (i.toRingHom.codRestrict _ fun s => m.sum_smul_div_pow_mem.2 ⟨fun g k => a s g (b k), m.is_integral_over_top _⟩)
    ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) ψ.toRingHom (fun s h => z s (congrArg Subtype.val h)) fun f h => by
      obtain ⟨P, q⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 h)
      refine ⟨_, Subtype.ext ((e' P).trans q), (MvPolynomial.comp_aeval_apply _ _ _).trans (.trans ?_ (congrArg (T.ev x) q))⟩
      rw [hx]; exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  exact ⟨g⁻¹ • x, fun s => (h s).trans (eval_action g x _)⟩
include m in
theorem number_field_evaluation_estimate (I : Ideal T.R) (h : f ∉ I.radical) : ∃ ψ : T.R →ₐ[Alg_100] ℂ, ψ f ≠ 0 ∧ ∀ a ∈ I, ψ a = 0 := by
  have i : (MvPolynomial.aeval (R := Alg_100) m.z).toRingHom.IsIntegral := fun a => by
    obtain ⟨P, p, q, r⟩ := m.alg_hom_eq_of_separable_pow a
    obtain ⟨Q, rfl, -, k⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := (MvPolynomial.aeval (R := Alg_100) m.z).toRingHom) P).2
      fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
    exact ⟨Q, k, (eval_map _ _).symm.trans q⟩
  haveI := isJacobsonRing_of_isIntegral' _ i
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M, ⟨a, b⟩, c⟩ := h
  haveI := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i M
  haveI : Algebra.IsIntegral Alg_100 (T.R ⧸ M) := ⟨by
    letI := Ideal.Quotient.field (M.comap (MvPolynomial.aeval (R := Alg_100) m.z).toRingHom)
    haveI := finite_of_finite_type_of_isJacobsonRing Alg_100 (_ ⧸ M.comap (MvPolynomial.aeval (R := Alg_100) m.z).toRingHom)
    have := ((algebraMap_isIntegral_iff (R := Alg_100)).2 inferInstance).trans _ _ (i.quotient (I := M))
    rwa [show RingHom.comp _ _ = algebraMap Alg_100 (T.R ⧸ M) from RingHom.ext fun c =>
      congrArg (Ideal.Quotient.mk M) ((MvPolynomial.aeval m.z).commutes c)] at this⟩
  letI := Ideal.Quotient.field M
  obtain ⟨φ⟩ := exists_complex_algebra_embedding (T.R ⧸ M)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ Alg_100 M), (map_ne_zero φ).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 c), fun x k =>
    (map_eq_zero φ).2 (Ideal.Quotient.eq_zero_iff_mem.2 (a k))⟩
theorem auxiliary_bound_of_tangent_identity {L : Type} [Field L] (ψ : T.R →+* L) {c : m.κ →₀ ℕ} : ψ (m.compare_compatible_matrix_images c) ≠ 0 ↔ ∀ i ∈ c.support, ψ (m.z i) ≠ 0 := by
  rw [compare_compatible_matrix_images, Finsupp.prod, map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i a => by rw [map_pow, pow_ne_zero_iff (Finsupp.mem_support_iff.1 a)]
theorem inv_product_pos_and_le_inv_mul_pow (o : A ∈ T.Op) (s : Set T.R) (a : s ⊆ T.exists_base_coordinates_of_galois_stable_line A) (b : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (h : ∀ x, (∀ u ∈ s, T.ev x u = 0) → T.ev x f = 0)
    {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : m.compare_compatible_matrix_images c * f ∈ (Ideal.span s).radical := by_contra fun n => by
  obtain ⟨ψ, p, q⟩ := m.number_field_evaluation_estimate _ n
  rw [map_mul, mul_ne_zero_iff] at p
  obtain ⟨x, e⟩ := m.specialize_of_kernel_inclusion (ThetaLevelHypotheses (A ⊓ m.Γ)).val (ψ.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg ψ z).trans (map_zero ψ)) (fun i => ⟨_, fun g r => m.mem_subgroup_space_of_mem_top i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.auxiliary_bound_of_tangent_identity ψ.toRingHom).1 p.1⟩
  exact p.2 ((e ⟨f, fun g r => b g r.1⟩).trans (h x fun u r => (e ⟨u, fun g t => a r g t.1⟩).symm.trans (q u (Ideal.subset_span r))))
theorem mem_of_fixed_evaluations (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) {x : T.X} (h : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ev (g • x) f = T.ev x f) : g ∈ A := by
  obtain ⟨t, b, e⟩ := m.sep A o le x _ h
  rwa [← inv_mul_eq_one.1 (m.free (t⁻¹ * g) (mul_mem (inv_mem (le b)) a) x 1 (by rw [mul_smul, e, inv_smul_smul, one_smul]))]

end PadicComplexRealization
end finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
