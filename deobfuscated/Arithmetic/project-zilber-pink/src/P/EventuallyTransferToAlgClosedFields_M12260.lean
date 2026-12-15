import P.ExistsChartForParameterFiber_M28940

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.valuation_polynomial_data_1.constantZero_1
open Set Function finite_scale_index.exists_large_orbit_image_subset MvPolynomial CompatibleLevelOperators Matrix
open Filter hiding map map_map map_id map_injective
open Algebra (adjoin subset_adjoin adjoin_le)
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}

scoped instance : IsAlgClosed Alg_100 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
def algebraic_valuation_subring (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring Alg_100 :=
  (V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap Alg_100 ℂ)
theorem vanishing_of_monomial_relations (s : Set T.R) (f : T.R) : f ∈ Subring.closure ((T.algebraic_relation_of_cofinite_specializations V K : Set T.R) ∪ s) ↔ f ∈ adjoin (algebraic_valuation_subring V K) s := by
  rw [Algebra.mem_adjoin_iff, show (T.algebraic_relation_of_cofinite_specializations V K : Set T.R) = range (algebraMap (algebraic_valuation_subring V K) T.R) from
    Set.ext fun _ => ⟨fun ⟨a, u, e⟩ => ⟨⟨a, u⟩, e⟩, fun ⟨a, e⟩ => ⟨a.1, a.2, e⟩⟩]
theorem tendsto_abs_eval_sub {P : Subring Alg_100 → Prop} (h : ∀ᶠ O in absolute_value_profile_condition Alg_100, P O) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧
    (∀ K, K₀ ≤ K → P (algebraic_valuation_subring ⊤ K)) ∧ eventual_valuation_property fun _ V => ∀ K, K₀ ≤ K → P (algebraic_valuation_subring V K) := by
  obtain ⟨E, u⟩ := exists_finset_of_eventually_profile h
  have := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := Alg_100)).2 inferInstance
  obtain ⟨N, n0, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ E
  have k := fun a (v : a ∈ E) => IntermediateField.subset_adjoin ℚ (Subtype.val '' (E : Set Alg_100)) ⟨a, v, rfl⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin (forall_mem_image.2 fun a _ => a.2),
    fun K l => u _ fun a v => ⟨trivial, l (k a v)⟩, N.natAbs, Int.natAbs_pos.2 n0, fun p hp n V w K l => u _ fun a v =>
      ⟨(V.valuation_le_one_iff _).1 ?_, l (k a v)⟩⟩
  obtain ⟨b, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)).1 ((hN a v).algebraMap (B := ℂ)).tower_top
  obtain ⟨x, y, c⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d => n (Int.natCast_dvd.1 d)
  have : V.valuation (1 - x * p) = 1 := V.valuation.map_one_sub_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (intCast_mem V x)) zero_le w)
  rw [← one_mul (V.valuation _), ← this, ← map_mul, this, show (1 - x * p : ℂ) = y * N by
    exact_mod_cast sub_eq_of_eq_add' c.symm, mul_assoc, ← zsmul_eq_mul _ N, ← map_zsmul, ← e]
  exact V.valuation_le_one ((y : V) * b)
def homogeneous_relation_matrix (V : ValuationSubring ℂ) : Ideal (algebraic_valuation_subring V ⊤) := (IsLocalRing.maximalIdeal V).comap
  (((algebraMap Alg_100 ℂ).comp (algebraic_valuation_subring V ⊤).subtype).codRestrict V fun a => a.2.1)
theorem mem_relation_matrix_iff {a : algebraic_valuation_subring V ⊤} : a ∈ homogeneous_relation_matrix V ↔ V.valuation (a.1 : ℂ) < 1 := V.valuation_lt_one_iff _
theorem homogeneous_relation_is_maximal : (homogeneous_relation_matrix V).IsMaximal := Ideal.isMaximal_iff.2 ⟨by simp [mem_relation_matrix_iff], fun J a _ n u => by
  have v : V.valuation (a.1 : ℂ) = 1 := ((V.valuation_le_one_iff _).2 a.2.1).antisymm (not_lt.1 (mt mem_relation_matrix_iff.2 n))
  convert J.mul_mem_left ⟨a.1⁻¹, (V.valuation_le_one_iff _).1 (by simp [v]), trivial⟩ u
  exact Subtype.ext (inv_mul_cancel₀ (show a.1 ≠ 0 from fun z => by simp [z] at v)).symm⟩
theorem exists_finite_eval_expansion {a : m.A V ⊤} : a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ ↔ a.1 ∈ homogeneous_relation_matrix V • (adjoin (algebraic_valuation_subring V ⊤) (range m.z)).toSubmodule := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨b, u, e⟩ := u
      rw [e, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul (r := ⟨b, (V.valuation_le_one_iff _).1 u.le, trivial⟩) (n := (1 : T.R)) (mem_relation_matrix_iff.2 u)
        ((Subalgebra.mem_toSubmodule _).2 (one_mem _))
    | zero => exact zero_mem _
    | add _ _ _ _ u v => exact add_mem u v
    | smul a _ _ u => exact mul_mem_ideal_smul_subalgebra ((vanishing_of_monomial_relations _ _).1 a.2) u
  obtain ⟨b, u, e⟩ := Submodule.smul_induction_on (p := fun f => ∃ b ∈ m.map_aeval_eq_zero_of_ker_le V ⊤, b.1 = f) h (fun r u n v =>
    ⟨_, Ideal.mul_mem_right ⟨n, (vanishing_of_monomial_relations _ _).2 v⟩ _ (Ideal.subset_span (a := ⟨_, (vanishing_of_monomial_relations _ _).2 (Subalgebra.algebraMap_mem _ r)⟩)
      ⟨r.1, mem_relation_matrix_iff.1 u, rfl⟩), (Algebra.smul_def r n).symm⟩) fun _ _ ⟨b, u, e⟩ ⟨c, v, f⟩ => ⟨_, add_mem u v, congrArg₂ _ e f⟩
  exact Subtype.ext e ▸ u
theorem monomial_formula_reindex (c : m.κ →₀ ℕ) : aeval m.z (monomial c (1 : Alg_100)) = m.compare_compatible_matrix_images c := by simp [aeval_monomial, PadicComplexRealization.compare_compatible_matrix_images]
theorem coordinate_mul_j_mem_adjoin (I) : m.z (I 0) * m.J I ∈ adjoin Alg_100 (range m.z) := mul_mem (subset_adjoin ⟨_, rfl⟩) ((m.full _).1 (m.lift_period_matrix I))
theorem ev_aeval (x : T.X) (P : MvPolynomial m.κ Alg_100) : aeval (fun i => T.ev x (m.z i)) P = T.ev x (aeval m.z P) :=
  (comp_aeval_apply _ _ P).symm
theorem aeval_eq_zero_of_vanishing {ι : Type} [Fintype ι] {f : ι → T.R} (h : ∀ i, f i ∈ adjoin Alg_100 (range m.z)) {g : T.R}
    (hg : g ∈ adjoin Alg_100 (range m.z)) (z : ∀ x, (∀ i, T.ev x (f i) = 0) → T.ev x g = 0) {c} (u : c ∈ m.χ) :
    ∃ (N : ℕ) (a : ι → T.R), (∀ i, a i ∈ adjoin Alg_100 (range m.z)) ∧ (m.compare_compatible_matrix_images c * g) ^ N = ∑ i, a i * f i := by
  choose P p using fun i => adjugate_entry_mem.1 (h i)
  obtain ⟨G, rfl⟩ := adjugate_entry_mem.1 hg
  obtain ⟨N, e⟩ : monomial c 1 * G ∈ (Ideal.span (range P) ⊔ RingHom.ker (aeval (R := Alg_100) m.z)).radical :=
    (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) _).le fun w v => by
      rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
      intro n
      obtain ⟨x, rfl⟩ := (m.homogeneous_system_of_integral_extension w).2 ⟨⟨c, u, fun i a e => n (by
        rw [aeval_monomial]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero a (by simp [e, Finsupp.mem_support_iff.1 a])))⟩,
        fun Q q => v Q (Ideal.mem_sup_right q)⟩
      exact (ev_aeval m x G).trans (z x fun i => by
        rw [← p, ← ev_aeval]; exact v _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨_, t, b, v, e⟩ := Submodule.mem_sup.1 e
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 t
  refine ⟨N, fun i => aeval m.z (a i), fun i => adjugate_entry_mem.2 ⟨_, rfl⟩, ?_⟩
  simpa [p, monomial_formula_reindex, RingHom.mem_ker.1 v] using congrArg (aeval m.z) e.symm
theorem exists_algebraic_specialization_unit : ∃ x, (∀ i, T.ev x (m.z i) ∈ Alg_100) := by
  obtain ⟨x⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (finite_place_approximation (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, u, v⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  obtain ⟨w, tez_100, twm_100⟩ := field_range_le_of_ratios_generate m.z (P := monomial c (1 : Alg_100)) fun e => Finset.prod_ne_zero_iff.2 (fun i a => pow_ne_zero (c i) (v i a))
    (by simpa [aeval_monomial, Finsupp.prod, -Finset.prod_eq_zero_iff] using congrArg (T.ev x) e)
  obtain ⟨y, e⟩ := (m.homogeneous_system_of_integral_extension fun i => w i).2 ⟨⟨c, u, fun i a e => tez_100 (by
    rw [eval_monomial]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero a (by
      simp [show w i = 0 from Subtype.ext e, Finsupp.mem_support_iff.1 a])))⟩,
    fun Q q => (aeval_algebraMap_apply ℂ w Q).trans (by rw [show aeval w Q = 0 from twm_100 Q q, map_zero])⟩
  exact ⟨y, fun i => congrFun e i ▸ (w i).2⟩
theorem witt_lift_and_cartier_image {x : T.X} (h : m.cartier_image_condition Alg_100 x) : ∀ᶠ O in absolute_value_profile_condition Alg_100, ∀ V K, O = algebraic_valuation_subring V K → m.WittCoordinateLift V x ∧ m.cartier_image_condition K x := by
  obtain ⟨c, u, v⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  refine (eventually_all.2 fun i => (eval_mem_weight_filtration (⟨_, h i⟩ : Alg_100)).and (eval_mem_weight_filtration (⟨_, h i⟩ : Alg_100)⁻¹)).mono ?_
  rintro _ a V K rfl
  refine ⟨⟨fun i => (a i).1.1, c, u, ?_⟩, fun i => (a i).1.2⟩
  simp only [PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i w => by
    rw [((V.valuation_le_one_iff (T.ev x (m.z i))).2 (a i).1.1).antisymm ((inv_le_one₀ (V.valuation.pos_iff.2 (v i w))).1
      ((map_inv₀ _ _).ge.trans ((V.valuation_le_one_iff (T.ev x (m.z i))⁻¹).2 (a i).2.1))), one_pow]
theorem local_coordinate_factorization (I) {g : T.R} (hg : g ∈ adjoin Alg_100 (range m.z)) : ∀ᶠ O in absolute_value_profile_condition Alg_100, ∀ V K, O = algebraic_valuation_subring V K → ∀ (a : m.A V K)
    (l : T.algebraic_relation_of_cofinite_specializations V K ≤ m.A V K) (y : Fin (T.n + 1) → m.A V K), a.1 = g * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ∀ (L : Type) [CommRing L] [Algebra (m.A V K) L] [IsLocalization.Away a L],
        ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : g * (m.z (I 0) * m.J I) = 0
  · refine .of_forall fun _ V K _ a l y e _ L _ _ _ => ?_
    have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans (Subtype.ext (e.trans h))⟩
    exact triv _
  obtain ⟨D, d1, d2, d3, analytic_complexity_bound⟩ := exists_chart_for_parameter_fiber m I (right_ne_zero_of_mul h)
  have n := (map_ne_zero_iff _ local_inclusion_injective).2 h
  let w := fun o : Option m.κ => o.elim (T.ι (g * (m.z (I 0) * m.J I)))⁻¹ fun i => T.ι (m.z i)
  have s := fun o => subset_adjoin (R := Alg_100) (mem_range_self (f := w) o)
  have s1 : ∀ f ∈ adjoin Alg_100 (range m.z), T.ι f ∈ adjoin Alg_100 (range w) := fun f u => (Subalgebra.mem_comap _
    (IsScalarTower.toAlgHom Alg_100 T.R T.Ω) f).1 (adjoin_le (range_subset_iff.2 fun i => (Subalgebra.mem_comap ..).2 (s (some i))) u)
  have all : ∀ (D) (S : Submodule (adjoin Alg_100 (range w)) T.Ω), residue_derivation_compatible (RingHom.id _) D → (∀ j, D (T.ι (m.z j)) ∈ S) →
      ∀ o, D (w o) ∈ S := fun D S d z => by
    have q : ∀ f ∈ adjoin Alg_100 (range m.z), D (T.ι f) ∈ S := fun f u => by
      induction u using Algebra.adjoin_induction with
      | mem _ u => exact u.elim fun i e => e ▸ z i
      | algebraMap c => exact (derivation_algebraic_eq_zero_2 d c).symm ▸ zero_mem S
      | add _ _ _ _ u v => rw [map_add, d.1]; exact add_mem u v
      | mul _ _ a b u v =>
        rw [map_mul, d.2, mul_comm (D _)]
        exact add_mem (S.smul_mem ⟨_, s1 _ a⟩ v) (S.smul_mem ⟨_, s1 _ b⟩ u)
    rintro (_ | j)
    · have := d.2 _ _ ▸ (congrArg D (mul_inv_cancel₀ n)).trans d.tendsto_of_flat_valuation_transfer
      convert S.smul_mem ⟨_, neg_mem (mul_mem (s none) (s none))⟩ (q _ (mul_mem hg (coordinate_mul_j_mem_adjoin m I)))
      refine mul_left_cancel₀ n ((eq_neg_of_add_eq_zero_left this).trans ?_)
      show -(_ * (T.ι _)⁻¹) = _ * (-((T.ι _)⁻¹ * (T.ι _)⁻¹) * _)
      field_simp
    · exact z j
  refine (coordinate_derivation_relations (fun b => T.ι (m.z (I b))) w (fun b => s (some _)) D d1 (fun b => derivation_algebraic_eq_zero_2 (d1 b)) d2 (fun b o =>
    (Submodule.mem_one.1 (all _ 1 (d1 b) (fun j => (d3 b j).elim fun r u => Submodule.mem_one.2
      ⟨⟨_, mul_mem (s none) (s1 _ (mul_mem hg u.1))⟩, ?_⟩) o)).elim fun a e => e ▸ a.2)
    fun D' d z => all D' ⊥ d (analytic_complexity_bound D' d z)).mono ?_
  · show (T.ι _)⁻¹ * _ = _
    rw [inv_mul_eq_iff_eq_mul₀ n, map_mul, ← u.2, map_mul _ g, mul_assoc]
  rintro _ u V K rfl a l y e e' L _ _ _
  obtain ⟨β, evr_100, blm_100, def_100⟩ := exists_column_choice_for_det_product (IsScalarTower.toAlgHom Alg_100 T.R T.Ω) local_inclusion_injective m.z (A := m.A V K) (vanishing_of_monomial_relations _) a (e.trans_ne h) L
  obtain ⟨α, hα⟩ := factorial_mem_prime_of_log_norm_bound (algebraMap Alg_100 T.R).injective (T.algebraic_relation_of_cofinite_specializations V K).subtype fun c => c.2.imp fun _ v => v.2
  rw [e] at def_100
  exact u _ L _ α β (fun c d v => Subtype.ext ((hα c).symm.trans ((congrArg _ v).trans (hα d)))) evr_100 (fun c =>
    ⟨fun ⟨d, v⟩ => d.2.elim fun c' t => (algebraMap Alg_100 T.R).injective (t.2.trans ((hα d).symm.trans (congrArg _ v))) ▸ t.1,
      fun v => ⟨⟨_, c, v, rfl⟩, (algebraMap Alg_100 T.R).injective (hα _)⟩⟩) def_100
    (fun c => (blm_100 _).trans (congrArg T.ι ((congrArg Subtype.val (eval₂Hom_C _ _ c)).trans (hα c).symm)))
    fun b => (blm_100 _).trans (congrArg T.ι ((congrArg Subtype.val (eval₂Hom_X' _ _ b)).trans (e' b)))
theorem homogeneous_ideal_dependence : ∃ π : Matrix (Fin (T.n + 1)) m.κ ℤ, ∀ x, x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z →
    (∀ i, x i ∈ adjoin Alg_100 (range m.z)) ∧ AlgebraicIndependent Alg_100 x ∧ ∀ i, IsIntegral (adjoin Alg_100 (range x)) (m.z i) := by
  obtain ⟨r, x, a, b, c⟩ := exists_nonzero_polynomial_small_degree (k := Alg_100) m.z
  obtain ⟨y, -⟩ := exists_algebraic_specialization_unit m
  obtain ⟨I, h, -⟩ := m.scalar_eq_zero_of_tangent_relation y
  obtain ⟨D, d1, d2, -, analytic_complexity_bound⟩ := exists_chart_for_parameter_fiber m I fun e => h (by rw [e, map_zero])
  have i : AlgebraicIndependent Alg_100 fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom Alg_100 T.R T.Ω)
    (algebraic_independence_of_dense_image D (fun b => (d1 b).exists_bounded_local_ideal_expansion) fun b => (d1 b).aeval_preserves_congruence (derivation_algebraic_eq_zero_2 (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have s : ∀ (S : Subalgebra Alg_100 T.R), (∀ j, m.z j ∈ S) → ∀ i, x i ∈ S := fun S u i =>
    (Submodule.span_le (p := S.toSubring.toAddSubgroup.toIntSubmodule)).2 (range_subset_iff.2 u) (a i)
  obtain rfl : r = T.n + 1 := le_antisymm (elliptic_relation_descent b (s ((Subalgebra.algebraicClosure _ T.R).restrictScalars Alg_100) fun j =>
    is_algebraic_of_mul_le_span_pow T.ι local_inclusion_injective i fun D' d z => analytic_complexity_bound D' d z j)) (elliptic_relation_descent i fun j => (c _).isAlgebraic)
  choose π e using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (a i)
  refine ⟨of π, fun x' e' => ?_⟩
  obtain rfl : x' = x := e'.trans (funext fun i => (Finset.sum_congr rfl fun j _ => (zsmul_eq_mul _ _).symm).trans (e i))
  exact ⟨s _ fun j => subset_adjoin ⟨j, rfl⟩, b, c⟩
theorem jacobian_common_zero {c} (h1 : ∀ I, m.z (I 0) * m.J I ∈ m.A V K) (h2 : ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.compare_compatible_matrix_images c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) (h3 : ∀ I (a : m.A V K) (l : T.algebraic_relation_of_cofinite_specializations V K ≤ m.A V K)
      (y : Fin (T.n + 1) → m.A V K), a.1 = m.compare_compatible_matrix_images c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ∀ (L : Type) [CommRing L] [Algebra (m.A V K) L] [IsLocalization.Away a L],
        ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale)
    (a : m.A V K) (l : T.algebraic_relation_of_cofinite_specializations V K ≤ m.A V K) (e : a.1 = m.compare_compatible_matrix_images c) :
    ((algebraMap (m.A V K) (Localization.Away a)).comp (Subring.inclusion l)).Smooth := by
  obtain ⟨N, b, hb⟩ := h2
  refine RingHom.Smooth.ofLocalizationSpanTarget _ (range fun I => algebraMap (m.A V K) _ ⟨_, h1 I⟩)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_iff_exists_fun.2 ⟨fun I => algebraMap _ _ (b I), ?_⟩)
      ((IsLocalization.Away.algebraMap_isUnit a).pow N)) ?_
  · rw [← map_pow, show a ^ N = ∑ I, b I * ⟨_, h1 I⟩ from Subtype.ext (by simpa [e] using hb), map_sum]
    simp only [map_mul]
  rintro ⟨_, I, rfl⟩
  have := IsLocalization.Away.mul' (Localization.Away a) 
    (Localization.Away (algebraMap (m.A V K) (Localization.Away a) ⟨_, h1 I⟩)) a ⟨_, h1 I⟩
  have := RingHom.Smooth.comp (f := C) (RingHom.smooth_algebraMap.2 inferInstance) ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    (h3 I (a * ⟨_, h1 I⟩) l (fun b => ⟨_, Subring.subset_closure (.inr ⟨I b, rfl⟩)⟩) (congrArg (· * _) e) (fun _ => rfl)
      (Localization.Away (algebraMap (m.A V K) (Localization.Away a) ⟨_, h1 I⟩)))).2
  rwa [RingHom.comp_assoc, eval₂Hom_comp_C] at this

theorem eventually_transfer_to_alg_closed_fields : intermediate_field_valuation_condition_14 := fun T m => by
  have := charZero_of_injective_algebraMap (algebraMap Alg_100 T.R).injective
  obtain ⟨π, hπ⟩ := homogeneous_ideal_dependence m
  obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩ := hπ _ rfl
  generalize hx : π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at x1 deformed_anticommutator cubic_parameter_bound
  have := IsIntegrallyClosed.of_equiv deformed_anticommutator.aevalEquiv.toRingEquiv
  obtain ⟨s, hs⟩ := exists_primitive_residue_multiple m.z cubic_parameter_bound
  have s1 : IsIntegral (adjoin Alg_100 (range x)) (∑ i, s i • m.z i) := IsIntegral.sum _ fun i _ => (cubic_parameter_bound i).zsmul _
  have s2 : ∑ i, s i • m.z i ∈ adjoin Alg_100 (range m.z) := sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  generalize hy : ∑ i, s i • m.z i = y at hs s1 s2
  let e := deformed_anticommutator.mvPolynomialOptionEquivPolynomialAdjoin
  have e1 : ∀ f, Polynomial.aeval y (e f) = aeval (fun o : Option _ => o.elim y x) f :=
    DFunLike.congr_fun (deformed_anticommutator.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin y)
  have e2 : ∀ f ∈ adjoin (adjoin Alg_100 (range x)) {y}, f ∈ adjoin Alg_100 (range fun o : Option _ => o.elim y x) := fun f u =>
    ((Algebra.adjoin_singleton_eq_range_aeval _ y).le u).elim fun Q v => adjugate_entry_mem.2 ⟨e.symm Q, by
      rw [← e1, e.apply_symm_apply]; exact v⟩
  have lo : ∀ q : Polynomial (adjoin Alg_100 (range x)), q.degree < (minpoly (adjoin Alg_100 (range x)) y).degree →
      Polynomial.aeval y q = 0 → q = 0 := fun q l z =>
    Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.isIntegrallyClosed_dvd s1 z) l
  have padic_field_derivation := fun z => Polynomial.derivative_ne_zero.2 (minpoly.natDegree_pos s1).ne'
    (lo _ (Polynomial.degree_derivative_lt (minpoly.ne_zero s1)) z)
  have D1 := e2 _ (Polynomial.aeval_mem_adjoin_singleton _ y (p := (minpoly (adjoin Alg_100 (range x)) y).derivative))
  have le : ∀ o : Option _, o.elim y x ∈ adjoin Alg_100 (range m.z) := Option.rec s2 x1
  obtain ⟨S, S1, -, paired_coordinate_locus_1⟩ := exists_approx_of_decomposition_invariant m.z (zero_mem (adjoin Alg_100 _))
  obtain ⟨x₀, r₀⟩ := exists_algebraic_specialization_unit m
  choose! N a a1 a2 using fun c (u : c ∈ m.χ) => aeval_eq_zero_of_vanishing m (coordinate_mul_j_mem_adjoin m) (one_mem _)
    (fun x z => (m.scalar_eq_zero_of_tangent_relation x).elim fun I v => (v.1 (z I)).elim) u
  obtain ⟨K₀, com_109, shifted_commutator_sandwich_eq_zero, N₀, n0, mul_106⟩ := tendsto_abs_eval_sub ((((linear_dependence_of_minpoly_degree_bound _ m.z ((MulEquiv.irreducible_iff e.symm).2 (minpoly.irreducible s1))
    (fun f => by rw [← e1, minpoly.isIntegrallyClosed_dvd_iff s1, ← map_dvd_iff e, e.apply_symm_apply]) le D1 padic_field_derivation
    fun i => e2 _ (hs i)).and ((sum_sq_norm_inner_matrix_mul_vec_eq m.z (adjoin_le (range_subset_iff.2 le) D1) padic_field_derivation).and
      (sum_sq_norm_inner_matrix_mul_vec_eq m.z (one_mem _) one_ne_zero))).and (paired_coordinate_locus_1.and (witt_lift_and_cartier_image m r₀))).and
    ((((eventually_all_finset m.χ).2 fun c u => eventually_all.2 fun I => (local_coordinate_factorization m I (adjugate_entry_mem.2 ⟨_, monomial_formula_reindex m c⟩)).and
      (eventually_mem_adjoin_subring (a1 c u I))).and (eventually_all.2 fun I => eventually_mem_adjoin_subring ((m.full _).1 (m.lift_period_matrix I)))).and
      ((exists_monic_polynomial_lift _ (minpoly.monic s1)).and (eventually_all.2 fun i => (valuation_sum_monomials_le_one (cubic_parameter_bound i)).and (eventually_mem_adjoin_subring (e2 _ (hs i)))))))
  have fr : ∀ {V K}, (S ⊆ adjoin (algebraic_valuation_subring V K) (range m.z) ∧ ∀ a ∈ adjoin (algebraic_valuation_subring V K) (range m.z), ∃ c ∈ adjoin (algebraic_valuation_subring V K) (range m.z),
      a - 0 * c ∈ Submodule.span (algebraic_valuation_subring V K) S) → ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (algebraic_valuation_subring V K) S := fun h f =>
    (vanishing_of_monomial_relations _ f).trans ⟨fun u => (h.2 f u).elim fun _ v => by simpa using v.2,
      fun u => (Subalgebra.mem_toSubmodule _).1 ((Submodule.span_le (p := Subalgebra.toSubmodule _)).2 h.1 u)⟩
  have transfer_definable_iff_from_distinguished_model : ∀ K, K₀ ≤ K → FiniteDimensional ℚ K → m.matrix_abs_value K := fun K l f => ⟨f, fun t u => polynomial_expression_bound_map_of_monomials (O := algebraic_valuation_subring ⊤ K)
    ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
      Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩ S1 fun f v => (fr (shifted_commutator_sandwich_eq_zero K l).1.2.1 f).1 (u v)⟩
  refine ⟨K₀, π, s, transfer_definable_iff_from_distinguished_model _ le_rfl com_109, fun K l f => ⟨transfer_definable_iff_from_distinguished_model K l f, ?_⟩⟩
  obtain ⟨N₁, n1, prime_condition_of_exponent_one⟩ := derivation_of_leibniz_1 K
  refine ⟨N₀ * N₁, mul_pos n0 n1, fun p hp n V v => ?_⟩
  replace mul_106 := fun K' (l' : K ≤ K') => mul_106 p hp (fun d => n (d.mul_right _)) V v K' (l.trans l')
  clear shifted_commutator_sandwich_eq_zero transfer_definable_iff_from_distinguished_model paired_coordinate_locus_1
  have g1 : ∀ K', K ≤ K' → ∀ I, m.J I ∈ m.A V K' := fun K' l' I => (vanishing_of_monomial_relations _ _).2 ((mul_106 K' l').2.1.2 I)
  have g2 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K'),
      m.compare_compatible_matrix_images c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K' l' c u =>
    ⟨N c, fun I => ⟨_, (vanishing_of_monomial_relations _ _).2 ((mul_106 K' l').2.1.1 c u I).2⟩, by simpa using a2 c u⟩
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := (mul_106 ⊤ le_top).1.1
  replace p2 := p2 _ homogeneous_relation_is_maximal.ne_top
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (mul_106 K le_rfl).2.2
  obtain ⟨Q, has_maximal_galois_displacement, weighted_value_condition⟩ := bracket_quadratic_form_le _ fun f => (vanishing_of_monomial_relations (V := V) (K := K) _ f).2
  refine ⟨⟨v, prime_condition_of_exponent_one p hp (fun d => n (d.mul_left _)) V v⟩, ⟨fun t => projection_eq_of_bracket_eq_zero _ homogeneous_relation_is_maximal.ne_top ((exists_finite_eval_expansion m (a := 1)).1 (t.ge trivial)),
    fun {a b} u => (p1 _ homogeneous_relation_is_maximal _ ((vanishing_of_monomial_relations _ _).1 a.2) _
    ((vanishing_of_monomial_relations _ _).1 b.2) ((exists_finite_eval_expansion m).1 u)).imp (exists_finite_eval_expansion m).2 (exists_finite_eval_expansion m).2⟩, fun K' l' c u => jacobian_common_zero m
      (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' l' I)) (g2 K' l' c u)
      fun I => ((mul_106 K' l').2.1.1 c u I).1 V K' rfl, ⟨g1 K le_rfl, g2 K le_rfl⟩, ⟨x₀, ((mul_106 K le_rfl).1.2.2 V K rfl).1⟩,
    fun K' l' c u I a l y e e' => ((mul_106 K' l').2.1.1 c u I).1 V K' rfl a l y e e' _,
    ⟨S, S1, fun K' l' f => (fr (mul_106 K' l').1.2.1 f).trans (frobenius_semilinear_generation _ S f).symm⟩, ?_⟩
  rw [hx, hy]
  refine ⟨deformed_anticommutator, fun i => (definable_formula_exists_arrays i).1 _ fun f => (vanishing_of_monomial_relations _ f).2, fun D d => ?_⟩
  obtain ⟨j, hj⟩ := factorial_mem_prime_of_log_norm_bound (α := algebraMap (adjoin Alg_100 (range x)) T.R) Subtype.val_injective
    (algebraMap (Subring.closure ((T.algebraic_relation_of_cofinite_specializations V K : Set T.R) ∪ range x)) T.R) fun f => ⟨⟨_, exists_finset_valuation_bound_of_mem_adjoin ((vanishing_of_monomial_relations _ _).1 f.2)⟩, rfl⟩
  have derivation_coordinate_eq_sum : ∀ q, Polynomial.aeval y (Polynomial.map j q) = Polynomial.aeval y q := fun q => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, show RingHom.comp _ j = _ from RingHom.ext hj, Polynomial.aeval_def]
  have deriv_eq_sub_base_value : Injective j := fun f g w => Subtype.ext ((hj f).symm.trans ((congrArg _ w).trans (hj g)))
  have tensor_valuation_bound : Q.map j = minpoly (adjoin Alg_100 (range x)) y := Polynomial.map_injective _ Subtype.val_injective (by
    rw [← has_maximal_galois_displacement, Polynomial.map_map, show RingHom.comp _ j = _ from RingHom.ext hj])
  rw [← minpoly.unique' _ y weighted_value_condition (by rw [← derivation_coordinate_eq_sum, tensor_valuation_bound, minpoly.aeval]) fun q w => or_iff_not_imp_left.2 fun z t => z
    ((Polynomial.map_eq_zero_iff deriv_eq_sub_base_value).1 (lo _ (by
      rwa [← tensor_valuation_bound, Polynomial.degree_map_eq_of_injective deriv_eq_sub_base_value, Polynomial.degree_map_eq_of_injective deriv_eq_sub_base_value]) ((derivation_coordinate_eq_sum q).trans t))),
    ← derivation_coordinate_eq_sum, ← Polynomial.derivative_map, tensor_valuation_bound] at d
  refine ⟨fun t => p2 (d ▸ (exists_finite_eval_expansion m).1 t), fun i => ?_⟩
  rw [d]
  have u := (definable_formula_exists_arrays i).2
  have exi_122 := fun f (t : f ∈ (T.algebraic_relation_of_cofinite_specializations V K : Set T.R) ∪ range x) => (adjoin (Subring.closure _) {y}).algebraMap_mem
    ⟨f, Subring.subset_closure t⟩
  generalize _ * m.z i = f at u ⊢
  induction u using Algebra.adjoin_induction with
  | mem _ u =>
    obtain ⟨_ | b, rfl⟩ := u
    exacts [subset_adjoin rfl, exi_122 _ (.inr ⟨b, rfl⟩)]
  | algebraMap c => exact exi_122 _ (.inl ⟨c.1, c.2, rfl⟩)
  | add _ _ _ _ u v => exact add_mem u v
  | mul _ _ _ _ u v => exact mul_mem u v

end finite_scale_index.valuation_polynomial_data_1.constantZero_1
