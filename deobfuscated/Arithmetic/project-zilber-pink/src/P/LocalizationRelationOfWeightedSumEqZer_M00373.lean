import P.ExistsBoundAfterMatrixMap_M24552
import P.ExistsResidueSpecialization_M32274

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization
open finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ} {x x' : T.X}

theorem mem_top_algebra (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : f ∈ m.B ⊤ A := m.sum_smul_div_pow_mem.2 ⟨a, m.is_integral_over_top f⟩
theorem WittCoordinateLift.smul (h : m.WittCoordinateLift V x) (a : g ∈ m.Γ) : m.WittCoordinateLift V (g • x) := by
  have : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.eval_smul_transform g f x, k g a]
  simpa only [WittCoordinateLift, this _ (m.mem_subgroup_space_of_mem_top _), this _ (m.mem_of_mem_function_space (m.mem_submonoid_of_conjugate_period_lattice V (K := ⊤) _))] using h
theorem eval_mem_of_generators_mem (h : ∀ i, T.ev x (m.z i) ∈ V) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.mem_valuation_subring_of_is_integral (T.ev x : T.R →+* ℂ) V (m.eval_mem_of_generators_mem_1 h) (m.sum_smul_div_pow_mem.1 a).2
theorem eval_specialization_eq_eval_1 (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨y, -, e⟩ := exists_balanced_affine_rescaling ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun b => m.eval_mem_of_generators_mem_1 h _ b.2
  exact (e a).1 ((show m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ y from Ideal.span_le.2 fun b ⟨c, l, q⟩ =>
    (e b).2 ((congrArg _ ((congrArg (T.ev x) q).trans ((T.ev x).commutes c))).trans_lt l)) k)
theorem is_algebraic_eval_of_cartier_image (h : m.cartier_image_condition Alg_100 x) (f : T.R) : IsAlgebraic ℚ (T.ev x f) :=
  ((m.is_integral_over_top f).map_of_comp_eq (T := Alg_100) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict Alg_100 fun a => m.generated_subring_le
    (S := Alg_100.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => show T.ev x _ ∈ Alg_100 by rw [AlgHom.commutes]; exact c.2) h a.2)
    (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ
theorem Ari_100.exists_embedding_transcendental_image (l : m.Ari_100 A) (a : g ∈ m.Γ) (n : g ∉ A) {c : m.κ →₀ ℕ} (k : c ∈ m.χ) (Q : Ideal T.R) [i : Q.IsPrime]
    (e : ∀ b ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ρ g b - b ∈ Q) : m.compare_compatible_matrix_images c ∈ Q := by
  have := m.inv_product_pos_and_le_inv_mul_pow l.op ((fun b => T.ρ g b - b) '' T.exists_base_coordinates_of_galois_stable_line A) (Set.image_subset_iff.2 fun b r => (ThetaLevelHypotheses A).sub_mem
    (m.sum_smul_div_pow_mem.1 (l.trace_span_of_paired_scalars ⊤ a (mem_top_algebra r))).1 r) (ThetaLevelHypotheses A).one_mem (fun x q => absurd (A.inv_mem_iff.1 (m.mem_of_fixed_evaluations l.op l.le (inv_mem a)
      fun b r => (eval_action g x b).symm.trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (q _ ⟨b, r, rfl⟩))))) n) k
  rw [mul_one] at this
  exact i.radical_le_iff.2 (Ideal.span_le.2 (Set.image_subset_iff.2 e)) this
@[reducible] def hypersurface_bound_of_jacobian (V : ValuationSubring ℂ) (le : A ≤ m.Γ) : Algebra (m.A V ⊤) (m.B V A) := (Subring.inclusion (m.top_bound_le_subgroup_bound le)).toAlgebra
theorem filtration_inf_bound {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : Subring.inclusion l a = ⟨a.1, l a.2⟩ := rfl
theorem algebraic_image_eq_of_residue_eq (le : A ≤ m.Γ) (a : m.A V ⊤) : letI := hypersurface_bound_of_jacobian V le; algebraMap (m.A V ⊤) (m.B V A) a = ⟨a.1, m.top_bound_le_subgroup_bound le a.2⟩ := filtration_inf_bound _ a
theorem ideal_extension_property (le : A ≤ m.Γ) {q : Ideal (m.B V A)} {a : m.A V ⊤} : letI := hypersurface_bound_of_jacobian V le
    a ∈ q.under (m.A V ⊤) ↔ ⟨a.1, m.top_bound_le_subgroup_bound le a.2⟩ ∈ q := Ideal.mem_comap
theorem Ari_100.exists_independent_descent (l : m.Ari_100 A) (i : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) : letI := hypersurface_bound_of_jacobian V l.le
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (_ : Algebra.IsInvariant (m.A V ⊤) (m.B V A) G)
      (_ : SMulCommClass G (m.A V ⊤) (m.B V A)) (_ : FaithfulSMul (m.A V ⊤) (m.B V A)) (q : m.Γ →* G), Function.Surjective q ∧
      (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧ ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.trace_span_of_paired_scalars V g.2 b.2⟩ := by
  letI := hypersurface_bound_of_jacobian V l.le
  obtain ⟨G, _, _, _, q, exists_injective_matrix_extension, k, cd, cont_diff_at_smul_fderiv_apply⟩ := l.exists_ring_model_of_galois_rat_func V
  refine ⟨G, inferInstance, inferInstance, inferInstance, ⟨fun b k => ⟨⟨_, i _ (fun g a => congrArg Subtype.val ((cont_diff_at_smul_fderiv_apply ⟨g, a⟩ b).symm.trans (k _))) (m.sum_smul_div_pow_mem.1 b.2).2⟩, rfl⟩⟩,
    ⟨exists_injective_matrix_extension.forall.2 fun g a b => ?_⟩, (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _), q, exists_injective_matrix_extension, k, cd, cont_diff_at_smul_fderiv_apply⟩
  have e : q g • algebraMap (m.A V ⊤) (m.B V A) a = algebraMap (m.A V ⊤) (m.B V A) a := by
    rw [algebraic_image_eq_of_residue_eq]; exact (cont_diff_at_smul_fderiv_apply g _).trans (Subtype.ext (m.mem_of_mem_function_space a.2 g g.2))
  rw [Algebra.smul_def a, Algebra.smul_def a, smul_mul', e]
theorem Ari_100.localization_relation_of_weighted_sum_eq_zero (l : m.Ari_100 A) (i : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) (a : m.A V ⊤)
    (k : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.trace_span_of_paired_scalars V r b.2⟩ - b ∈ q) → ⟨_, m.top_bound_le_subgroup_bound l.le a.2⟩ ∈ q) :
    (Localization.awayMap (Subring.inclusion (m.top_bound_le_subgroup_bound l.le)) a).Etale ∧ (Localization.awayMap (Subring.inclusion (m.top_bound_le_subgroup_bound l.le)) a).Finite := by
  letI := hypersurface_bound_of_jacobian V l.le
  obtain ⟨G, _, _, _, _, _, _, q, exists_injective_matrix_extension, o, -, cont_diff_at_smul_fderiv_apply⟩ := l.exists_independent_descent i
  exact localization_away_etale_and_finite (G := G) a (exists_injective_matrix_extension.forall.2 fun g n r j e => k g g.2 (mt (o g).2 n) r j fun b => cont_diff_at_smul_fderiv_apply g b ▸ e b)
theorem exists_valuation_over_prime_2 (q : Ideal (m.B V A)) [q.IsPrime] : ∃ w : ValuationSubring T.Ω, ∀ b : m.B V A, T.ι b.1 ∈ w ∧
    (w.valuation (T.ι b.1) < 1 ↔ b ∈ q) := exists_alg_closed_valuation_extension (f := T.ι.comp (m.B V A).subtype) (local_inclusion_injective.comp Subtype.val_injective) q
theorem Ari_100.double_pair_ring_condition (l : m.Ari_100 A) : m.SplitInvariantFrame ⊤ A := ⟨m.top_bound_le_subgroup_bound l.le, fun c k a e => l.localization_relation_of_weighted_sum_eq_zero (fun _ r _ => m.lie_span_eq_top r) a fun g r n q _ i => by
  obtain ⟨w, u⟩ := exists_valuation_over_prime_2 q
  obtain ⟨Q, _, j⟩ := exists_balanced_affine_rescaling T.ι w fun f => m.mem_valuation_subring_of_is_integral T.ι w (fun a b => (u ⟨a, m.top_bound_le_subgroup_bound l.le b⟩).1) (m.is_integral_over_top f)
  exact (u _).2.1 ((j _).1 (e ▸ l.exists_embedding_transcendental_image r n k Q fun b t => (j _).2 ((u _).2.2 (i ⟨b, mem_top_algebra t⟩))))⟩

namespace Num_100
variable (h : m.Num_100 V K π s p) (hp : p.Prime)
include h
theorem mem_linearized_chart_top : (p : m.A V ⊤) ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := mem_chart_of_algebra_map (c := p) (by simpa using h.derivation_of_leibniz_1.1) _ (by simp)
theorem valuation_lt_one_of_prime_membership (c : Alg_100) (r) (q : Ideal (m.A V ⊤)) (n : q ≠ ⊤) (a : ⟨algebraMap Alg_100 T.R c, m.derivation_variable_mem_supported r⟩ ∈ q) : V.valuation (c : ℂ) < 1 :=
  by_contra fun z => n (q.eq_top_of_isUnit_mem a (.of_mul_eq_one ⟨_, m.derivation_variable_mem_supported (c := c⁻¹) (by simpa using inv_mem' V z)⟩
    (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [mul_inv_cancel₀ fun e => z (by simp [e]), map_one]; rfl)))))
theorem exists_translate_conjugate_period_lattice (l : m.Ari_100 A) (c : m.ConjugatePeriodLattice V m.Γ x x') : ∃ g ∈ m.Γ, m.ConjugatePeriodLattice V A (g • x) x' := by
  let e (x : T.X) (a : m.WittCoordinateLift V x) := (IsLocalRing.residue V).comp (((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V
    fun b => eval_mem_of_generators_mem a.1 b.2)
  have k : ∀ a b : V, IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (V.valuation_lt_one_iff _)
  obtain ⟨g, a, r⟩ := l.conj V (.id _) (e x c.1) (e x' c.2.1) (by rintro _ rfl; simp) fun b r =>
    ⟨b, rfl, ((k _ _).2 (c.2.2 b.1 (m.sum_smul_div_pow_mem.2 ⟨r, (m.sum_smul_div_pow_mem.1 b.2).2⟩))).symm⟩
  exact ⟨_, inv_mem a, c.1.smul (inv_mem a), c.2.1, fun b t => eval_action g x b ▸ (k _ _).1 (r ⟨b, t⟩).symm⟩
include hp
theorem exists_pow_mul_mem (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : ∃ n : ℕ, (p : T.R) ^ n * f ∈ m.B V A :=
  (h.den hp f).imp fun _ i => m.sum_smul_div_pow_mem.2 ⟨(ThetaLevelHypotheses A).mul_mem (pow_mem (natCast_mem _ p) _) a, i⟩
theorem chart_bound_le_of_column_choice (q : Ideal (m.A V ⊤)) [i : q.IsPrime] (a : (p : m.A V ⊤) ∈ q) : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, e⟩ => by
  have p0 : (p : Alg_100) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨n, r⟩ := embedding_norm_bound_of_galois_bounds hp V h.derivation_of_leibniz_1.1 (isAlgebraic_nat p) (mem_algebraicClosure_iff.1 c.2) (Nat.cast_ne_zero.2 hp.ne_zero) l
  refine i.mem_of_pow_mem n (q.mem_of_dvd ⟨⟨_, m.derivation_variable_mem_supported (c := c ^ n / p) ((V.valuation_le_one_iff _).1 (by
    simpa using div_le_one_of_le₀ r.le zero_le))⟩, Subtype.ext ?_⟩ a)
  rw [Subring.coe_pow, e, ← map_pow, ← congrArg (algebraMap Alg_100 T.R) (mul_div_cancel₀ (c ^ n) p0), map_mul, map_natCast]; rfl
theorem exists_embedding_transcendental_image (o : A ∈ T.Op) (le : A ≤ m.Γ) (e : m.SplitInvariantFrame V A) (a : g ∈ m.Γ) (c : m.ConjugatePeriodLattice V A (g • x) x) : g ∈ A := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.2.1.2
  have z : ∀ f ∈ m.A V ⊤, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.eval_smul_transform g f x, m.mem_of_mem_function_space k g a]
  let φ (x : T.X) (a : m.WittCoordinateLift V x) := ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V fun b => eval_mem_of_generators_mem a.1 b.2
  let t := Subring.inclusion l ⟨_, m.mem_submonoid_of_conjugate_period_lattice V d⟩
  have u1 : IsUnit (φ x c.2.1 t) := (V.valuation_eq_one_iff _).2 u
  have mem_subfield_of_algebraic_sequence : IsUnit (φ _ c.1 t) := (V.valuation_eq_one_iff _).2 ((congrArg _ (z _ (m.mem_submonoid_of_conjugate_period_lattice V d))).trans u)
  have := ring_hom_ext_of_congruent (etale_comp_localization_of_away_map (e d k ⟨_, m.mem_submonoid_of_conjugate_period_lattice V d⟩ rfl).1) _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    (IsLocalization.Away.lift t mem_subfield_of_algebraic_sequence) (IsLocalization.Away.lift t u1) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Subtype.ext (z (Subring.inclusion l b).1 (by rw [filtration_inf_bound]; exact b.2))) fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers t) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 (c.2.2 b.1 b.2)))) b)
  refine m.mem_of_fixed_evaluations (x := x) o le a fun f r => ?_
  obtain ⟨n, q⟩ := h.exists_pow_mul_mem hp r
  have := RingHom.congr_fun this (algebraMap (m.B V A) _ ⟨_, q⟩)
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  replace this : T.ev (g • x) (p ^ n * f) = T.ev x (p ^ n * f) := congrArg Subtype.val this
  simpa [hp.ne_zero] using this
theorem split_invariant_frame_of_valuation (l : m.Ari_100 A) (u : ∀ g ∈ m.Γ, ∀ w, m.ValuationIntegralityCriterion V w → (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A) :
    m.SplitInvariantFrame V A := by
  letI := hypersurface_bound_of_jacobian V l.le
  haveI := h.linear_dependence_of_minpoly_degree_bound
  obtain ⟨G, _, _, _, _, _, _, κ, exists_injective_matrix_extension, def_101, -, cont_diff_at_smul_fderiv_apply⟩ := l.exists_independent_descent fun _ => h.exi_104
  haveI := Algebra.IsInvariant.isIntegral (m.A V ⊤) (m.B V A) G
  have u' : ∀ (g : m.Γ) (r : Ideal (m.B V A)), r.IsPrime → r.under (m.A V ⊤) = m.map_aeval_eq_zero_of_ker_le V ⊤ →
      (∀ b, κ g • b - b ∈ r) → g.1 ∈ A := fun g r _ e i => by
    obtain ⟨w, k⟩ := exists_valuation_over_prime_2 r
    exact u g g.2 w (fun a => ⟨(k ⟨_, m.top_bound_le_subgroup_bound l.le a.2⟩).1, (k ⟨_, m.top_bound_le_subgroup_bound l.le a.2⟩).2.trans (by rw [← e, ideal_extension_property])⟩) fun b t =>
      (k _).2.2 (cont_diff_at_smul_fderiv_apply g _ ▸ i ⟨b, t⟩ :)
  choose t t1 t2 using fun g : G => show ∃ t ∉ m.map_aeval_eq_zero_of_ker_le V ⊤, g ≠ 1 →
      t ∈ (Ideal.span (Set.range fun b : m.B V A => g • b - b)).under (m.A V ⊤) by
    by_contra! k
    obtain ⟨g, rfl⟩ := exists_injective_matrix_extension g
    obtain ⟨r, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (m.map_aeval_eq_zero_of_ker_le V ⊤) _ fun t z => by_contra fun n => (k t n).2 z
    exact (k 1 ((Ideal.ne_top_iff_one _).1 h.linear_dependence_of_minpoly_degree_bound.ne_top)).1 ((def_101 g).2
      (u' g r b c fun b => a (Ideal.subset_span ⟨b, rfl⟩)))
  have matrix_submodule_bound_combined : ∏ g, t g ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ := fun z => let ⟨g, _, z⟩ := h.linear_dependence_of_minpoly_degree_bound.prod_mem_iff.1 z; t1 g z
  refine ⟨m.top_bound_le_subgroup_bound l.le, fun c k a e => l.localization_relation_of_weighted_sum_eq_zero (fun _ => h.exi_104) a fun g r n q hq i => by_contra fun z => ?_⟩
  have symmetric_shear_conjugation : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.trace_span_of_paired_scalars V r b.2⟩ - b ∈ q) →
      (p : m.A V ⊤) ∈ q.under _ ∨ a ∈ q.under _ := fun g r n q _ i => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, v⟩ := exists_valuation_over_prime_2 q
    have p1 : w.valuation (T.ι p) = 1 := (is_unit_at_iff_valuation_eq_one w (v p).1).2 (mt (v p).2.1 (by simpa [Ideal.mem_comap] using z))
    obtain ⟨Q, j, o⟩ := exists_balanced_affine_rescaling T.ι w fun f => by
      obtain ⟨N, d⟩ := h.den hp f
      have := (w.valuation_le_one_iff _).2 (m.mem_valuation_subring_of_is_integral T.ι w (fun a b => (v ⟨a, m.top_bound_le_subgroup_bound l.le b⟩).1) d)
      rwa [map_mul, map_mul, map_pow, map_pow, p1, one_pow, one_mul, w.valuation_le_one_iff] at this
    refine (ideal_extension_property l.le).2 <| (v ⟨_, m.top_bound_le_subgroup_bound l.le a.2⟩).2.1 ((o _).1 (e.symm.subst (motive := (· ∈ Q)) (l.exists_embedding_transcendental_image r n k Q fun b t => ?_)))
    obtain ⟨N, d⟩ := h.exists_pow_mul_mem hp t
    refine (j.mem_or_mem ?_).resolve_left fun z : (p : T.R) ^ N ∈ Q => ((o _).1 (j.mem_of_pow_mem N z)).ne p1
    simpa [mul_sub] using (o _).2 ((v _).2.2 (i ⟨_, d⟩))
  have sq := h.chart_bound_le_of_column_choice hp (q.under (m.A V ⊤)) ((symmetric_shear_conjugation g r n q hq i).resolve_right (mt (ideal_extension_property l.le).1 z))
  obtain ⟨N, b, antilinear_part_eq⟩ := h.gen.2 c k
  let J (I : Fin (T.n + 1) → m.κ) : m.A V ⊤ := ⟨_, mul_mem (m.coordinate_mem_of_irreducible_chart V (I 0)) (m.subspace_le_top_image (h.gen.1 I))⟩
  obtain ⟨I, hI⟩ : ∃ I, algebraMap _ (m.B V A) (J I) ∉ q := by
    by_contra! w
    refine z ((ideal_extension_property l.le).1 ((Ideal.IsPrime.under (m.A V ⊤) q).mem_of_pow_mem (r := a) N ?_))
    rw [show a ^ N = ∑ I, ⟨_, m.subspace_le_top_image (b I).2⟩ * J I from Subtype.ext (by simp [J, e, antilinear_part_eq])]
    exact sum_mem fun I _ => Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 (w I))
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := integral_extension_local_lifting (B := m.B V A) (Subring.inclusion (m.truncated_cubic_coefficient_le V)) (fun b => ⟨_, m.coordinate_mem_of_irreducible_chart V (I b)⟩) (a * J I) p (∏ g, t g)
    (m.map_aeval_eq_zero_of_ker_le V ⊤) q (h.exists_unique_adic_variable_lift ⊤ le_top c k I _ _ _ (congrArg (· * _) e) fun _ => rfl)
    (l.localization_relation_of_weighted_sum_eq_zero (fun _ => h.exi_104) _ fun g r n q hq i => (ideal_extension_property l.le).1 <| (symmetric_shear_conjugation g r n q hq i).elim (Ideal.mul_mem_right _ _)
      fun z => Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ z)).1
    (l.localization_relation_of_weighted_sum_eq_zero (fun _ => h.exi_104) _ fun g r n q _ i => (ideal_extension_property l.le).1 <| (q.under (m.A V ⊤)).mul_mem_right _ (Ideal.prod_mem _ (Finset.mem_univ _)
      (Ideal.comap_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun b => by rw [cont_diff_at_smul_fderiv_apply]; exact i b)) (t2 (κ ⟨g, r⟩) (mt (def_101 _).1 n))))).1
    (Nat.cast_ne_zero.2 hp.ne_zero) (fun z => matrix_submodule_bound_combined (z ▸ zero_mem _)) (fun w => (hq.mem_or_mem ((map_mul _ _ _).subst (motive := (· ∈ q)) w)).elim z hI)
    (fun n j b ⟨d, w⟩ => by
      have p0 : (p : T.R) ^ n * ((p ^ n : Alg_100)⁻¹ • b.1) = b.1 := by
        rw [← map_natCast (algebraMap Alg_100 T.R), ← map_pow, ← Algebra.smul_def, smul_inv_smul₀ (by simp [hp.ne_zero])]
      refine ⟨⟨_, m.sum_smul_div_pow_mem.2 ⟨(ThetaLevelHypotheses A).smul_mem (m.sum_smul_div_pow_mem.1 b.2).1 _, h.integral_field_realization_norm_of_coords fun v o => ?_⟩⟩, Subtype.ext (by simpa using p0.symm)⟩
      have : (∏ g, t g).1 ^ j * ((p ^ n : Alg_100)⁻¹ • b.1) = d.1 := mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) (by
        rw [algebraic_image_eq_of_residue_eq, map_natCast] at w; rw [mul_left_comm, p0]; exact congrArg Subtype.val w)
      have := (v.valuation_le_one_iff _).2 (this ▸ o.int (m.sum_smul_div_pow_mem.1 d.2).2)
      rwa [map_mul, map_mul, map_pow, map_pow, o.exists_adjoin_coeffs_of_valuation_cover matrix_submodule_bound_combined, one_pow, one_mul, v.valuation_le_one_iff] at this)
    (Ideal.span_mono fun b ⟨d, v, w⟩ => ⟨⟨b.1, d, ⟨(V.valuation_le_one_iff _).1 v.le, trivial⟩, w.symm⟩, Ideal.mem_comap.1 (sq (mem_chart_of_algebra_map v b w)), rfl⟩) (by
      rintro ⟨_, d, v, rfl⟩ w
      exact mem_chart_of_algebra_map (h.valuation_lt_one_of_prime_membership d v.1 (q.under _) (Ideal.comap_ne_top _ hq.ne_top) (Ideal.mem_comap.2 w)) _ rfl)
  exact n (u' ⟨g, r⟩ y mixed_anticommutator_eq_scaled_delta y2 (h_le_4472 (MulSemiringAction.toAlgEquiv _ _ (κ ⟨g, r⟩)) fun b => by
    rw [MulSemiringAction.toAlgEquiv_apply, cont_diff_at_smul_fderiv_apply]; exact i b))
theorem linear_combination_kernel_trivial (l : m.Ari_100 A) (a : g ∈ m.Γ) (e : ∀ b ∈ m.B V A, T.ρ g b = b) : g ∈ A := by_contra fun n => by
  obtain ⟨x, -, c, k, u⟩ := h.exists_bounded_eliminant_of_invariant_family
  have := l.exists_embedding_transcendental_image a n k ⊥ fun b t => by
    obtain ⟨N, d⟩ := h.exists_pow_mul_mem hp t
    simpa [hp.ne_zero, sub_eq_zero] using e _ d
  simp [show m.compare_compatible_matrix_images c = 0 from this] at u
theorem split (le : A ≤ m.Γ) (u : m.ValuationIntegralityCriterion V w) (b : f ∈ m.B V A) (n : f ≠ 0) : ∃ c : Alg_100, (c : ℂ) ∈ V ∧ ∃ s ∈ m.B V A, ∃ r ∈ m.B V A,
    w.valuation (T.ι s) = 1 ∧ w.valuation (T.ι r) = 1 ∧ s * f = algebraMap Alg_100 T.R c * r := by
  obtain ⟨c, e⟩ := h.val u (T.ι f)
  have c0 := e ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ local_inclusion_injective).2 n)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.exists_column_choice_for_det_product le u (m.sum_smul_div_pow_mem.1 b).1 ((ThetaLevelHypotheses A).algebraMap_mem c) (fun z => c0 (by simp [z]))
    ((w.valuation_le_one_iff _).1 (by rw [map_div₀, e, div_self c0]))
  refine ⟨c, (u.algebraic_relation_of_cofinite_specializations c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 (u.int (m.sum_smul_div_pow_mem.1 b).2))), s, s1, r, r1, v,
    mul_right_cancel₀ c0 ?_, q.trans (mul_comm _ _)⟩
  rw [← map_mul, ← map_mul, ← q, map_mul, map_mul, v, e]
theorem inertia_action_of_finite_order (l : m.Ari_100 A) (n : ¬ p ∣ A.relIndex m.Γ) : m.SplitInvariantFrame V A := h.split_invariant_frame_of_valuation hp l fun g a w u i => h.linear_combination_kernel_trivial hp l a fun b t => by
  letI := hypersurface_bound_of_jacobian V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, -, -, cd, cont_diff_at_smul_fderiv_apply⟩ := l.exists_independent_descent fun _ => h.exi_104
  obtain ⟨q, _, e⟩ := u.exists_common_valuation_denominator A
  refine congrArg Subtype.val ((cont_diff_at_smul_fderiv_apply ⟨g, a⟩ ⟨b, t⟩).symm.trans <| dist_le_of_observable_family_close.T.inertia_action_of_finite_order (G := q.inertia G) q (fun g b => g.2 b) (fun z => ((e _).1 z).ne
    ((congrArg _ (map_natCast (T.ι.comp (m.B V A).subtype) _)).trans (valuation_nat_eq_one_of_not_dvd_1 w hp (by simpa using (u p).2.2 h.mem_linearized_chart_top)
      fun d => n (cd ▸ d.trans (Subgroup.card_subgroup_dvd_card _))))) (fun b z => ?_)
    ⟨κ ⟨g, a⟩, fun b => by rw [cont_diff_at_smul_fderiv_apply]; exact (e _).2 (i b.1 b.2)⟩ ⟨b, t⟩)
  obtain ⟨c, v, s, s1, r, r1, s2, r2, k⟩ := h.split hp l.le u b.2 fun q => z (Subtype.ext q)
  exact ⟨algebraMap (m.A V ⊤) _ ⟨_, m.derivation_variable_mem_supported v⟩, ⟨s, s1⟩, ⟨r, r1⟩, fun g => smul_algebraMap g.1 _, fun z => ((e _).1 z).ne s2,
    fun z => ((e _).1 z).ne r2, Subtype.ext k⟩
theorem star (l : m.Ari_100 A) (exists_unique_adic_variable_lift : m.SplitInvariantFrame V A) {σ : ℂ ≃+* ℂ} {Φ : T.R ≃+* T.R} (matrix_transform_bound_mono_1 : T.compatible_automorphisms σ Φ) (successor_submodule_condition : SiegelGeometry.weighted_degree_sequence_condition.preserves_tagged_data V σ)
    (z : ∀ i, Φ (m.z i) = m.z i) (co : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) (c : m.WittCoordinateLift V x) (r : m.cartier_image_condition Alg_100 x)
    (mv : T.orbit_approximation σ Φ A x x) (b : f ∈ m.B V A) : Φ f ∈ m.B V A ∧ (∀ w, m.ValuationIntegralityCriterion V w → w.valuation (T.ι (Φ f - f)) < 1) ∧
      ∀ x, m.WittCoordinateLift V x → V.valuation (T.ev x (Φ f - f)) < 1 := by
  letI := hypersurface_bound_of_jacobian V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, exists_injective_matrix_extension, o, -, cont_diff_at_smul_fderiv_apply⟩ := l.exists_independent_descent fun _ => h.exi_104
  have k : ∀ a : Alg_100, (a : ℂ) ∈ V → ∃ d : Alg_100, V.valuation (d : ℂ) < 1 ∧ Φ (algebraMap Alg_100 T.R a) = algebraMap Alg_100 T.R (a + d) := fun a v =>
    ⟨⟨σ a, mem_algebraicClosure_iff.2 (SiegelGeometry.ArithmeticMatrixTheory.equivariant_orbit_linear_map σ.toRingHom (mem_algebraicClosure_iff.1 a.2))⟩ - a,
      successor_submodule_condition _ (mem_algebraicClosure_iff.1 a.2) v, eq_of_agree_on_eigenvectors fun x => by rw [matrix_transform_bound_mono_1.1, add_sub_cancel, AlgHom.commutes]; rfl⟩
  have pow_mul_unit_identity : ∀ a ∈ m.A V ⊤, Φ a ∈ m.A V ⊤ := m.generated_subring_le (S := (m.A V ⊤).comap Φ.toRingHom) (fun a v => show Φ _ ∈ m.A V ⊤ by
    obtain ⟨d, l, e⟩ := k a v
    rw [e]; exact m.derivation_variable_mem_supported (add_mem v ((V.valuation_le_one_iff _).1 l.le))) fun i => show Φ _ ∈ m.A V ⊤ by rw [z]; exact m.coordinate_mem_of_irreducible_chart V i
  have finite_intersection_property : ∀ f ∈ m.B V A, Φ f ∈ m.B V A := fun f b => m.sum_smul_div_pow_mem.2 ⟨fun g a => by
    rw [← co f (m.sum_smul_div_pow_mem.1 b).1 g (l.le a), (m.sum_smul_div_pow_mem.1 b).1 g a], m.integral_elem_map Φ.toRingHom (fun a t =>
      isIntegral_algebraMap (x := (⟨_, pow_mul_unit_identity a t⟩ : m.A V ⊤))) (m.sum_smul_div_pow_mem.1 b).2⟩
  obtain ⟨Ψ, h_loc_9708⟩ : ∃ Ψ : m.B V A →+* m.B V A, ∀ b, (Ψ b).1 = Φ b := ⟨Φ.toRingHom.restrict _ _ finite_intersection_property, fun _ => rfl⟩
  obtain ⟨w, u⟩ := h.pow_dvd_of_mem_sup_span
  obtain ⟨q, _, e⟩ := u.exists_common_valuation_denominator A
  obtain ⟨d, _, e'⟩ := exists_prime_of_valuation_2 (A := A) c.1
  have shifted_commutator_sandwich_eq_zero : ∀ (g : G) b, Ψ (g • b) = g • Ψ b := exists_injective_matrix_extension.forall.2 fun g b => Subtype.ext (by
    simp only [cont_diff_at_smul_fderiv_apply, h_loc_9708]; exact co _ (m.sum_smul_div_pow_mem.1 b.2).1 g g.2)
  have mul_106 : ∀ a : m.A V ⊤, Ψ (algebraMap _ _ a) - algebraMap _ _ a ∈ q := fun a => by
    obtain ⟨a', t, v⟩ := m.generated_subring_le (S := (((Ideal.Quotient.mk q).comp Ψ).eqLocus (Ideal.Quotient.mk q)).map (m.B V A).subtype)
      (fun a v => ⟨⟨_, m.top_bound_le_subgroup_bound l.le (m.derivation_variable_mem_supported v)⟩, Ideal.Quotient.eq.2 ((e _).2 (by
        obtain ⟨d, l, e⟩ := k a v
        simpa [h_loc_9708, e] using (u.valuation_map_lt_one_iff_2 d).2 l)), rfl⟩)
      (fun i => ⟨⟨_, m.top_bound_le_subgroup_bound l.le (m.coordinate_mem_of_irreducible_chart V i)⟩, congrArg (Ideal.Quotient.mk q) (Subtype.ext ((h_loc_9708 _).trans (z i))), rfl⟩) a.2
    rw [← (Subtype.ext v : a' = algebraMap _ _ a)]
    exact Ideal.Quotient.eq.1 t
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ g : G, (∀ b, g • b - b ∈ d) → g = 1 := exists_injective_matrix_extension.forall.2 fun g i => (o g).2 (A.inv_mem_iff.1 (h.exists_embedding_transcendental_image hp l.op l.le exists_unique_adic_variable_lift
    (inv_mem g.2) ⟨c.smul (inv_mem g.2), c, fun b t => by simpa [cont_diff_at_smul_fderiv_apply, eval_action] using (e' _).1 (i ⟨b, t⟩)⟩))
  have scaled_product_le_scaled_sq : ∀ b, Ψ b - b ∈ d := fun b => (e' _).2 (by
    simpa [h_loc_9708, mv _ (m.sum_smul_div_pow_mem.1 b.2).1] using successor_submodule_condition _ (is_algebraic_eval_of_cartier_image r _) (eval_mem_of_generators_mem c.1 b.2))
  have key : ∀ y : Ideal (m.B V A), y.IsPrime → m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ y.under _ → ⟨_, sub_mem (finite_intersection_property f b) b⟩ ∈ y := fun y _ t => by
    rw [show (⟨_, sub_mem (finite_intersection_property f b) b⟩ : m.B V A) = Ψ ⟨f, b⟩ - ⟨f, b⟩ from Subtype.ext (by simp [h_loc_9708])]
    exact dist_le_of_observable_family_close.T.star (A := m.A V ⊤) q d y (fun a t => (ideal_extension_property l.le).2 ((e' _).2 (eval_specialization_eq_eval_1 c.1 ((u a).2.1 ((e _).1 ((ideal_extension_property l.le).1 t))))))
      (fun a v => t ((u a).2.1 ((e _).1 ((ideal_extension_property l.le).1 v)))) Ψ shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq ⟨f, b⟩
  refine ⟨finite_intersection_property f b, fun w u => ?_, fun x c => ?_⟩
  · obtain ⟨y, i, e⟩ := u.exists_common_valuation_denominator A
    exact (e _).1 (key y i fun a t => (ideal_extension_property l.le).2 ((e _).2 ((u a).2.2 t)))
  · obtain ⟨y, i, e⟩ := exists_prime_of_valuation_2 (A := A) c.1
    exact (e _).1 (key y i fun a t => (ideal_extension_property l.le).2 ((e _).2 (eval_specialization_eq_eval_1 c.1 t)))
end Num_100

end finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization
