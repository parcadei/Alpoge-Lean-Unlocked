import P.OrthogonalTripotentDecomposition_M23159
import P.ExistsChartForParameterFiber_M37141
import P.AlgebraicIndependentOfAdjoinEqTop_M20496

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integer_exponent_data.B
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization MvPolynomial finite_scale_index.exists_large_orbit_image_subset finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x x' : T.X} {ι : Type} {H F : T.X → ℂ} {j : ℕ}

theorem spec [Fintype ι] (c : ι → ℂ) (g : ι → T.R) (h : ∀ x, ∑ i, c i * T.ev x (g i) = 0) (Λ : ℂ →ₗ[Alg_100] Alg_100) :
    ∑ i, Λ (c i) • g i = 0 := by
  let b := Module.Basis.ofVectorSpace Alg_100 T.R
  have li : LinearIndependent ℂ fun k x => T.ev x (b k) := LinearIndependent.comp (T.ind _ b.linearIndependent.linearIndepOn_id)
    (fun k => ⟨b k, k, rfl⟩) fun _ _ e => b.injective (congrArg Subtype.val e)
  let φ := (Finsupp.mapRange.linearMap (Algebra.linearMap Alg_100 ℂ)).comp b.repr.toLinearMap
  have e : ((Finsupp.linearCombination ℂ fun k x => T.ev x (b k)).restrictScalars Alg_100).comp φ =
      LinearMap.pi fun x => (T.ev x).toLinearMap := b.ext fun k => by ext x; simp [φ]
  have z : ∑ i, c i • φ (g i) = 0 := linearIndependent_iff.1 li _ (by
    rw [map_sum]; ext x
    refine Eq.trans ?_ (h x)
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c i * · x) (LinearMap.congr_fun e (g i)))
  refine b.repr.injective (Finsupp.ext fun k => ?_)
  have := congrArg (fun F => Λ (F k)) z
  simp only [Finsupp.finset_sum_apply, map_sum, map_smul, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, map_zero] at this ⊢
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [mul_comm, mul_comm (c i)]
  exact (Λ.map_smul _ _).symm
theorem sum_smul_mem_torsion_submodule [Fintype ι] {c : ι → ℂ} {g : ι → T.R} (e : ∀ x, H x = ∑ i, c i * T.ev x (g i)) (h : ∀ a ∈ A, ∀ x, H (a • x) = H x)
    (Λ : ℂ →ₗ[Alg_100] Alg_100) : ∑ i, Λ (c i) • g i ∈ T.exists_base_coordinates_of_galois_stable_line A := fun a k => by
  have := spec c (fun i => T.ρ a (g i) - g i) (fun x => by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, eval_action, ← e, h _ (inv_mem k), sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this
theorem exists_finite_eval_expansion {S : Set T.R} (h : H ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ S) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose f a b using fun i => (g i).2
  exact ⟨l, c, f, a, fun x => by simp only [Finset.sum_apply, ← b, Pi.smul_apply, smul_eq_mul]⟩
def has_prescribed_valuation_exponents (T : CompatibleLevelOperators) : Subalgebra ℂ (T.X → ℂ) := Algebra.adjoin ℂ (Set.range fun f x => T.ev x f)
theorem exists_evaluation_linear_combination (h : H ∈ has_prescribed_valuation_exponents T) (i : ∀ a ∈ A, ∀ x, H (a • x) = H x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.exists_base_coordinates_of_galois_stable_line A) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, -, e⟩ := exists_finite_eval_expansion (S := Set.univ) (Submodule.span_mono (fun _ q => Set.image_univ.ge ((Submonoid.closure_le (S :=
    MonoidHom.mrange (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))).2 (fun _ => id) q)) ((Algebra.adjoin_eq_span ℂ _).le h))
  refine exists_finite_eval_expansion (Submodule.span_mono ?_ (Set.mem_of_eq_of_mem (by ext x; simp [e]) (deriv_eq_sum_of_weighted_sum (k := Alg_100) Finset.univ c fun i x => T.ev x (g i))))
  rintro _ ⟨Λ, rfl⟩
  exact ⟨_, sum_smul_mem_torsion_submodule e i Λ, by ext x; simp [Algebra.smul_def]⟩
theorem mv_polynomial_aeval_function_apply {R : Type} [CommRing R] [Algebra R ℂ] (y : ι → T.X → ℂ) (P : MvPolynomial ι R) (x : T.X) :
    aeval y P x = aeval (y · x) P := comp_aeval_apply _ (Pi.evalAlgHom R (fun _ => ℂ) x) P
def ScaledAdjointPair_1 (y : ι → T.R) (u : T.R) (F : T.X → ℂ) : Prop := ∀ x₀, T.ev x₀ u ≠ 0 → ∃ P Q : MvPolynomial ι ℂ,
  aeval (fun i => T.ev x₀ (y i)) Q ≠ 0 ∧ ∀ x, T.ev x u ≠ 0 → F x * aeval (fun i => T.ev x (y i)) Q = aeval (fun i => T.ev x (y i)) P
theorem flat_bound_of_surjective_tests [Finite ι] {y : ι → T.R} {u : T.R} (h : ScaledAdjointPair_1 y u F) {c} (k : c ∈ m.χ) :
    ∃ n, (fun x => T.ev x ((m.compare_compatible_matrix_images c * u) ^ (n + 1)) * F x) ∈ has_prescribed_valuation_exponents T := by
  let Y : Option (ι ⊕ m.κ) → T.R := fun o => o.elim u (Sum.elim y m.z)
  let ε : MvPolynomial _ ℂ →ₐ[ℂ] (T.X → ℂ) := aeval fun i x => T.ev x (Y i)
  have r : ∀ P, ε P ∈ has_prescribed_valuation_exponents T := fun P => (Algebra.adjoin_mono (Set.range_comp_subset_range Y _))
    ((Algebra.adjoin_range_eq_range_aeval ℂ _).ge ⟨P, rfl⟩)
  let 𝔞 : Ideal (MvPolynomial (Option (ι ⊕ m.κ)) ℂ) := ⟨⟨⟨{Q | ε Q * F ∈ has_prescribed_valuation_exponents T}, fun a b => by
    simpa only [Set.mem_setOf_eq, map_add, add_mul] using add_mem a b⟩, by simp⟩, fun P Q a => by
      simpa only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] using mul_mem (r P) a⟩
  obtain ⟨n, e⟩ : (c.prod fun i j => X (some (.inr i)) ^ j) * X none ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine fun ξ z => by_contra fun n => ?_
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, aeval_X, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at n
    obtain ⟨A, l, fx⟩ := m.valuation_polynomial_estimate_of_field_hypotheses Y
    obtain ⟨x, e⟩ := m.specialize_of_kernel_inclusion (aeval Y) (aeval ξ) l.op (fun s => (Algebra.adjoin_le (S := ThetaLevelHypotheses A) (Set.range_subset_iff.2 fx))
      ((Algebra.adjoin_range_eq_range_aeval Alg_100 _).ge ⟨s, rfl⟩)) (fun s q => (aeval_map_algebraMap ℂ ξ s).symm.trans (z _ (show _ ∈ has_prescribed_valuation_exponents T by
        rw [show ε (map (algebraMap Alg_100 ℂ) s) = 0 from _root_.funext fun x => by
          rw [mv_polynomial_aeval_function_apply, aeval_map_algebraMap, ← comp_aeval_apply, q, map_zero]; rfl, zero_mul]; exact zero_mem _)))
      (fun i => X (some (.inr i))) (fun i => aeval_X _ _) ⟨c, k, fun i a q => n.1 i a (by
        rw [aeval_X] at q; rw [q, zero_pow (Finsupp.mem_support_iff.1 a)])⟩
    obtain rfl : ξ = fun i => T.ev x (Y i) := _root_.funext fun i => by simpa using e (X i)
    obtain ⟨P, Q, a, b⟩ := h x n.2
    refine mul_ne_zero n.2 a (Eq.trans ?_ (z (X none * rename (some ∘ .inl) Q) (show _ ∈ has_prescribed_valuation_exponents T from
      Set.mem_of_eq_of_mem (Eq.symm ?_) (r (X none * rename (some ∘ .inl) P)))))
    · rw [map_mul, aeval_X, aeval_rename]; rfl
    · ext x
      simp only [ε, Pi.mul_apply, mv_polynomial_aeval_function_apply, map_mul, aeval_X, aeval_rename]
      by_cases q : T.ev x u = 0
      · simp [Y, q]
      · exact (congrArg _ ((b x q).symm.trans (mul_comm _ _))).trans (mul_assoc _ _ _).symm
  refine ⟨n, Set.mem_of_eq_of_mem ?_ (show _ ∈ has_prescribed_valuation_exponents T from 𝔞.pow_mem_of_pow_mem e n.le_succ)⟩
  ext x
  simp [ε, Y, PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod]
theorem exists_residue_specialization [Fintype ι] (a ξ : ι → V) (u : V.valuation (∑ i, (a i).1 * ξ i) = 1) : ∃ l : ι → Alg_100, (∀ i, (l i : ℂ) ∈ V) ∧
    V.valuation (∑ i, (l i).1 * ξ i) = 1 ∧ ∀ η : ι → V, (∀ i, (η i).1 ∈ Alg_100) → V.valuation (∑ i, (l i).1 * η i) = 1 →
      V.valuation (∑ i, (a i).1 * η i) = 1 := by
  let r := IsLocalRing.residue V
  have shifted_commutator_sandwich_eq_zero : ∀ a : V, V.valuation a = 1 ↔ r a ≠ 0 := fun a => ((IsLocalRing.residue_ne_zero_iff_isUnit a).trans (V.valuation_eq_one_iff a)).symm
  have mul_106 : ∀ a ξ : ι → V, V.valuation (∑ i, (a i).1 * ξ i) = 1 ↔ ∑ i, r (a i) • r (ξ i) ≠ 0 := fun a ξ => by
    simpa using shifted_commutator_sandwich_eq_zero (∑ i, a i * ξ i)
  let k : Subfield (IsLocalRing.ResidueField V) := ⟨(Alg_100.toSubalgebra.toSubring.comap V.subtype).map r, by
    rintro _ ⟨c, q, rfl⟩
    by_cases z : r c = 0
    · exact ⟨c, q, by rw [z, inv_zero]⟩
    have v := (shifted_commutator_sandwich_eq_zero c).2 z
    exact ⟨⟨c.1⁻¹, inv_mem' V v.not_lt⟩, Alg_100.inv_mem q, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
      ((congrArg r (Subtype.ext (inv_mul_cancel₀ fun e => by simp [e] at v))).trans (map_one r)))⟩⟩
  obtain ⟨Λ, n⟩ := exists_linear_form_preserving_nonvanishing (k := k) ((mul_106 _ _).1 u)
  choose l q e using fun i => (Λ (r (a i))).2
  refine ⟨fun i => ⟨l i, q i⟩, fun i => (l i).2, (mul_106 l ξ).2 (by simp only [e]; exact n), fun η s t => (mul_106 _ _).2 fun z => (mul_106 l η).1 t ?_⟩
  have := congrArg (fun y => (Λ y).1) z
  simp only [map_sum, map_zero, AddSubmonoidClass.coe_finset_sum] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (r (a i)), e]
  exact (congrArg Subtype.val (Λ.map_smul ⟨r (η i), η i, s i, rfl⟩ _)).symm
theorem eval_coefficient_linear_combination [Fintype ι] {a : ι → ℂ} {b : ι → T.R} (h : SurjectiveParabolicLieEndomorphism j H) (e : ∀ x, H x = ∑ i, a i * T.ev x (b i)) (x : T.X) :
    H x = ∑ i, a i * T.ev x ((T.recursive_weight_bound (b i)).coeff j) := by
  have := Polynomial.eq_of_infinite_eval_eq (.monomial j (H x)) (∑ i, .C (a i) * (T.recursive_weight_bound (b i)).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s (z : s ≠ 0) => by
      have := (h (.mk0 s z) x).symm.trans (e _)
      simp only [← eval_weight_polynomial, Units.val_mk0] at this
      simpa [Polynomial.eval_finset_sum, Polynomial.eval_map, mul_comm] using this)
  simpa using congrArg (·.coeff j) this
def BoundedProjectionData (V : ValuationSubring ℂ) : Subring (ℂ × ℂ) where
  carrier := {p | p.1 ∈ V ∧ p.2 ∈ V ∧ V.valuation (p.1 - p.2) < 1}
  one_mem' := ⟨one_mem V, one_mem V, by simp⟩
  zero_mem' := ⟨zero_mem V, zero_mem V, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by
    rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]; exact V.valuation.map_add_lt a.2.2 b.2.2⟩
  neg_mem' a := ⟨neg_mem a.1, neg_mem a.2.1, by rw [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, Valuation.map_sub_swap]; exact a.2.2⟩
  mul_mem' := fun {p q} a b => ⟨mul_mem a.1 b.1, mul_mem a.2.1 b.2.1, by
    rw [Prod.fst_mul, Prod.snd_mul, show p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + q.2 * (p.1 - p.2) by ring]
    exact V.valuation.map_add_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 a.1)).trans_lt b.2.2))
      ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 b.2.1)).trans_lt a.2.2))⟩
section
variable {a a' b b' : ℂ}
theorem window_unit_ne_zero (u : V.valuation a = 1) : a ≠ 0 := fun z => by simp [z] at u
theorem mem_adjoin_and_derivation (u : V.valuation a = 1) : a ∈ V := (V.valuation_le_one_iff _).1 u.le
theorem valuation_factors_eq_one_of_mul_eq_one (h : a ∈ V) (k : b ∈ V) (u : V.valuation (a * b) = 1) : V.valuation a = 1 ∧ V.valuation b = 1 :=
  (IsUnit.mul_iff.1 ((V.valuation_eq_one_iff (⟨a, h⟩ * ⟨b, k⟩)).2 u)).imp (V.valuation_eq_one_iff _).1 (V.valuation_eq_one_iff _).1
theorem diagonal_mem_projection (h : a ∈ V) : (a, a) ∈ BoundedProjectionData V := ⟨h, h, by simp⟩
theorem valuation_one_of_bounded_projection (h : (a, a') ∈ BoundedProjectionData V) (u : V.valuation a = 1) : V.valuation a' = 1 :=
  (V.valuation.map_eq_of_sub_lt ((V.valuation.map_sub_swap _ _).trans_lt (h.2.2.trans_eq u.symm))).trans u
theorem bounded_projection_inv (h : (a, a') ∈ BoundedProjectionData V) (u : V.valuation a = 1) : (a⁻¹, a'⁻¹) ∈ BoundedProjectionData V := ⟨inv_mem' V u.not_lt, inv_mem' V (valuation_one_of_bounded_projection h u).not_lt, by
  rw [inv_sub_inv (window_unit_ne_zero u) (window_unit_ne_zero (valuation_one_of_bounded_projection h u)), map_div₀, map_mul, u, valuation_one_of_bounded_projection h u, one_mul, div_one, Valuation.map_sub_swap]; exact h.2.2⟩
theorem bounded_projection_cancel_left (h : (a, a') ∈ BoundedProjectionData V) (u : V.valuation a = 1) (k : (a * b, a' * b') ∈ BoundedProjectionData V) : (b, b') ∈ BoundedProjectionData V := by
  simpa [window_unit_ne_zero u, window_unit_ne_zero (valuation_one_of_bounded_projection h u)] using mul_mem (bounded_projection_inv h u) k
end
theorem aeval_conjugate_diagonal {f} (h : T.ideal_tuple_condition j f) (s : ℂˣ) (x : T.X) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem prod_vars_is_homogeneous (R : Type) [CommRing R] (I : Fin j → ι) : (∏ l, X (I l) : MvPolynomial ι R).IsHomogeneous j := by
  simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun _ _ => isHomogeneous_X R _
def valuation_bound_polynomial_eval (x x' : T.X) : T.R →+* ℂ × ℂ := (T.ev x : T.R →+* ℂ).prod (T.ev x')
theorem evaluation_pair_mem (h : m.ConjugatePeriodLattice V A x x') {f} (k : f ∈ m.B V A) : (T.ev x f, T.ev x' f) ∈ BoundedProjectionData V := ⟨eval_mem_of_generators_mem h.1.1 k, eval_mem_of_generators_mem h.2.1.1 k, h.2.2 f k⟩
theorem conjugate_period_lattice_of_bounded_eval (a : m.WittCoordinateLift V x) (b : m.WittCoordinateLift V x') (h : ∀ j, ∀ f ∈ m.B V A, T.ideal_tuple_condition j f → (T.ev x f, T.ev x' f) ∈ BoundedProjectionData V) : m.ConjugatePeriodLattice V A x x' :=
  ⟨a, b, fun f k => (show f ∈ (BoundedProjectionData V).comap (valuation_bound_polynomial_eval x x') by
    rw [← weight_polynomial_eval_one f, Polynomial.eval_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (h j _ (coeff_recursive_weight_mem k j) (recursive_coeff_mem_1 f j)) (pow_mem (one_mem _) _)).2.2⟩
theorem coordinate_congruence_smul (h : m.ConjugatePeriodLattice V A x x') {t t' : ℂˣ} (c : (t.1, t'.1) ∈ BoundedProjectionData V) (u : V.valuation t.1 = 1) : m.ConjugatePeriodLattice V A (t • x) (t' • x') :=
  conjugate_period_lattice_of_bounded_eval (h.1.exists_adjoin_coeffs_of_valuation_cover u) (h.2.1.exists_adjoin_coeffs_of_valuation_cover (valuation_one_of_bounded_projection c u)) fun j f k d => by
    rw [aeval_conjugate_diagonal d, aeval_conjugate_diagonal d]; exact mul_mem (pow_mem c j) (evaluation_pair_mem h k)
theorem conjugate_lattice_of_inclusion {B : Subgroup T.G} (l : B ≤ A) (h : m.ConjugatePeriodLattice V B x x') : m.ConjugatePeriodLattice V A x x' :=
  ⟨h.1, h.2.1, fun f k => h.2.2 f (m.sum_smul_div_pow_mem.2 ⟨fun g a => (m.sum_smul_div_pow_mem.1 k).1 g (l a), (m.sum_smul_div_pow_mem.1 k).2⟩)⟩
theorem exists_coordinate_valuation_one_1 (a : m.WittCoordinateLift V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, u⟩ := (witt_coordinate_lift_iff.1 a).2; (ultrametric_theta_torsion_criterion k).imp u
theorem eval_smul_of_invariant {f} (h : f ∈ T.exists_base_coordinates_of_galois_stable_line A) {g} (a : g ∈ A) (x : T.X) : T.ev (g • x) f = T.ev x f := by rw [← T.eval_smul_transform g f x, h g a]
theorem ideal_tuple_condition_sum [Fintype ι] (c : ι → Alg_100) {g : ι → T.R} (h : ∀ i, T.ideal_tuple_condition j (g i)) : T.ideal_tuple_condition j (∑ i, c i • g i) := fun s x => by
  simp only [map_sum, map_smul, fun i => h i s x, Finset.mul_sum, mul_smul_comm]
structure Ari_100 (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (p : ℕ) (A : Subgroup T.G) : Prop where
  g_of_lefschetz_and_symmetric_operators : IntegralValuations.PairedRepresentationBounds m V p
  op : A ∈ T.Op
  le : A ≤ m.Γ
  exists_unique_adic_variable_lift : m.SplitInvariantFrame V A
structure Mie_100 (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (A : Subgroup T.G) (u : T.R) (F : T.X → ℂ) : Prop where
  mem : u ∈ m.A V ⊤ ∧ ∃ w, T.ideal_tuple_condition w u
  lq : ∃ (ι : Type) (_ : Finite ι) (y : ι → T.R), ScaledAdjointPair_1 y u F
  hm : SurjectiveParabolicLieEndomorphism 0 F
  inv : ∀ g ∈ A, ∀ x, T.ev x u ≠ 0 → F (g • x) = F x
  norm_sq_mul_pow_le_sum_of_squares : ∀ x, m.WittCoordinateLift V x → V.valuation (T.ev x u) = 1 → F x ∈ V
variable {p : ℕ} {u : T.R} (analytic_integral_condition_holds : analytic_integral_condition_1) (l : Ari_100 m V p A) (h : Mie_100 m V A u F) (a : m.WittCoordinateLift V x) (b : V.valuation (T.ev x u) = 1)
include analytic_integral_condition_holds l h a b
theorem addition_formula_derivatives : ∃ s ∈ m.A V ⊤, V.valuation (T.ev x s) = 1 ∧ ∃ (i j r : ℕ) (c : Fin r → V) (f : Fin r → m.B V A), T.ideal_tuple_condition i s ∧
    (∀ i, T.ideal_tuple_condition j (f i)) ∧ ∀ x, T.ev x s * F x = ∑ i, (c i).1 * T.ev x (f i) := by
  obtain ⟨c, k, v⟩ := a.2
  obtain ⟨ι, _, y, q⟩ := h.lq
  obtain ⟨n, e⟩ := flat_bound_of_surjective_tests q k
  obtain ⟨w, d⟩ := h.mem.2
  have s := pow_mem (mul_mem (m.mem_submonoid_of_conjugate_period_lattice V c) h.mem.1) (n + 1)
  obtain ⟨r, c', f, fx, e⟩ := exists_evaluation_linear_combination (A := A) e fun g t x => by
    rw [eval_smul_of_invariant (m.mem_of_mem_function_space s) (l.le t)]
    by_cases z : T.ev x u = 0
    · simp [z]
    · rw [h.inv g t x z]
  obtain ⟨N, r, c', f, e'⟩ := analytic_integral_condition_holds T m V p l.g_of_lefschetz_and_symmetric_operators A l.op l.le l.exists_unique_adic_variable_lift u h.mem.1 ⟨x, a, b⟩ r c' f fx
    (fun x i _ z => e x ▸ mul_mem (m.eval_mem_of_generators_mem_1 i.1 _ s) (h.norm_sq_mul_pow_le_sum_of_squares x i z)) c k
  have d' := total_degree_mul_le_of_add_le (total_degree_pow_le_of_mul_le (m.monomial_degree_condition c) N) (total_degree_pow_le_of_mul_le (total_degree_mul_le_of_add_le (m.monomial_degree_condition c) d) (n + 1))
  exact ⟨_, mul_mem (pow_mem (m.mem_submonoid_of_conjugate_period_lattice V c) N) s, by simp [v, b], _, _, r, c', fun i => ⟨_, coeff_recursive_weight_mem (f i).2 _⟩, d', fun i => recursive_coeff_mem_1 _ _,
    eval_coefficient_linear_combination (H := fun x => T.ev x _ * F x) (fun t x => by simp only [aeval_conjugate_diagonal d', h.hm t x, pow_zero, one_mul]; exact mul_assoc _ _ _) fun x => by
      rw [← e', ← e, map_mul, map_pow, mul_assoc]⟩
theorem mem_bounded_projection_of_period_lattice (k : m.ConjugatePeriodLattice V A x x') : (F x, F x') ∈ BoundedProjectionData V := by
  obtain ⟨s, q, v, -, -, r, c, f, -, -, e⟩ := addition_formula_derivatives analytic_integral_condition_holds l h a b
  refine bounded_projection_cancel_left (evaluation_pair_mem k (m.top_bound_le_subgroup_bound l.le q)) v ?_
  rw [e, e, prod_mk_sum]
  exact sum_mem fun i _ => mul_mem (diagonal_mem_projection (c i).2) (evaluation_pair_mem k (f i).2)
theorem valuation_unit_factors (k : V.valuation (F x) = 1) : ∃ j, ∃ f ∈ m.B V A, T.ideal_tuple_condition j f ∧ V.valuation (T.ev x f) = 1 ∧ ∀ x', m.WittCoordinateLift V x' →
    m.cartier_image_condition Alg_100 x' → V.valuation (T.ev x' f) = 1 → V.valuation (T.ev x' u) = 1 ∧ V.valuation (F x') = 1 := by
  obtain ⟨s, q, v, i, j, r, c, f, -, d', e⟩ := addition_formula_derivatives analytic_integral_condition_holds l h a b
  obtain ⟨w, d⟩ := h.mem.2
  obtain ⟨c', ist_101, ite_101, ite_102⟩ := exists_residue_specialization c (fun i => ⟨_, eval_mem_of_generators_mem a.1 (f i).2⟩) (by rw [← e, map_mul, v, k, one_mul])
  have t : ∑ i, c' i • (f i).1 ∈ m.B V A := sum_mem fun i _ => Algebra.smul_def (c' i) (f i).1 ▸ mul_mem (m.top_bound_le_subgroup_bound l.le (m.derivation_variable_mem_supported (ist_101 i))) (f i).2
  have ev : ∀ x, T.ev x (∑ i, c' i • (f i).1) = ∑ i, (c' i).1 * T.ev x (f i) := fun x => by simp [Algebra.smul_def]
  refine ⟨_, _, mul_mem (m.top_bound_le_subgroup_bound l.le h.mem.1) t, total_degree_mul_le_of_add_le d (ideal_tuple_condition_sum c' d'), by rw [map_mul, map_mul, b, ev, ite_101, one_mul], fun x' a' r' v' => ?_⟩
  obtain ⟨v1, v2⟩ := valuation_factors_eq_one_of_mul_eq_one (m.eval_mem_of_generators_mem_1 a'.1 _ h.mem.1) (eval_mem_of_generators_mem a'.1 t) ((congrArg _ (map_mul _ _ _)).symm.trans v')
  exact ⟨v1, (valuation_factors_eq_one_of_mul_eq_one (m.eval_mem_of_generators_mem_1 a'.1 _ q) (h.norm_sq_mul_pow_le_sum_of_squares x' a' v1) ((congrArg _ (e x')).trans (ite_102 (fun i => ⟨_, eval_mem_of_generators_mem a'.1 (f i).2⟩)
    (fun i => mem_algebraicClosure_iff.2 (is_algebraic_eval_of_cartier_image r' _)) (ev x' ▸ v2)))).2⟩

end finite_scale_index.integer_exponent_data.B
