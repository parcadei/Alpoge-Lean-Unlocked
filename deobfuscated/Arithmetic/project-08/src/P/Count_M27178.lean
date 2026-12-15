import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_holds

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finrank_translate_le_add_one {N M P : Submodule k K} (hNM : N ≤ M) (h_le_3861 : M ≤ P) :
    Module.rank k (Quot P N) = Module.rank k (Quot P M) + Module.rank k (Quot M N) := by
  have hS : N.submoduleOf P ≤ M.submoduleOf P := fun x hx => hNM hx
  let g : Quot P N →ₗ[k] Quot P M := Submodule.factor hS
  let f : M →ₗ[k] Quot P N := (N.submoduleOf P).mkQ ∘ₗ Submodule.inclusion h_le_3861
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  have exists_det_difference_representation : LinearMap.ker f = N.submoduleOf M := by
    ext x
    show (N.submoduleOf P).mkQ (Submodule.inclusion h_le_3861 x) = 0 ↔ x ∈ N.submoduleOf M
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hrange : LinearMap.range f = LinearMap.ker g := by
    ext q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨x, hx⟩
      have h1 := (Submodule.Quotient.eq _).mp hx
      simp only [LinearMap.mem_ker, g]
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have h2 : ((p : K)) = (x : K) - ((Submodule.inclusion h_le_3861 x - p : P) : K) := by
        simp
      show (p : K) ∈ M
      rw [h2]
      exact M.sub_mem x.2 (hNM h1)
    · intro hp
      simp only [LinearMap.mem_ker, g] at hp
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hp
      exact ⟨⟨p, hp⟩, rfl⟩
  have e1 : Quot M N ≃ₗ[k] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ exists_det_difference_representation.symm).trans f.quotKerEquivRange
  have h3 := LinearMap.rank_range_add_rank_ker g
  rw [LinearMap.range_eq_top.mpr hg, rank_top, ← hrange, ← e1.rank_eq] at h3
  exact h3.symm

theorem exists_rank_bound_of_valuation_le {M N : Submodule k K} (h : M ≤ N) : Module.rank k (Quot M N) = 0 := by
  have : Subsingleton (Quot M N) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact h (M.sub_mem a.2 b.2)
  exact rank_subsingleton' k _

theorem rank_map_eq_of_equivariance (f : K →ₗ[k] K) (hf : Function.Injective f) {M N M' N' : Submodule k K}
    (hM : M.map f = M') (hN : N.map f = N') :
    Module.rank k (Quot M N) = Module.rank k (Quot M' N') := by
  subst hM hN
  let e := M.equivMapOfInjective f hf
  refine (Submodule.Quotient.equiv (N.submoduleOf M) ((N.map f).submoduleOf (M.map f)) e ?_).rank_eq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hw, hwy⟩ := y.2
    have hzw : z = w := hf (hzy.trans hwy.symm)
    subst hzw
    refine ⟨⟨z, hw⟩, hz, ?_⟩
    ext
    simp [e, hwy]

theorem rank_quot_inf_eq_rank_sup_quot (p p' : Submodule k K) :
    Module.rank k (Quot p (p ⊓ p')) = Module.rank k (Quot (p ⊔ p') p') := by
  refine ((Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotientInfEquivSupQuotient p p')).rank_eq
  ext x
  simp [Submodule.submoduleOf]

theorem rank_eq_rank_quot_add_rank {h_loc_19327 L : Submodule k K} (h : h_loc_19327 ≤ L) :
    Module.rank k L = Module.rank k (Quot L h_loc_19327) + Module.rank k h_loc_19327 := by
  rw [← (Submodule.submoduleOfEquivOfLe h).rank_eq]
  exact (Submodule.rank_quotient_add_rank _).symm

end field_condition_holds

namespace field_condition_holds

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_map_mul_left_iff {B : Submodule k K} {u x : K} (hu : u ≠ 0) :
    x ∈ B.map (LinearMap.mulLeft k u) ↔ u⁻¹ * x ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [← mul_assoc, inv_mul_cancel₀ hu] using hb
  · intro h
    exact ⟨u⁻¹ * x, h, by simp [← mul_assoc, mul_inv_cancel₀ hu]⟩

theorem algebraic_over_adjoin {t x : K} : x ∈ exists_seq_lift_with_algebraic_extension k t ↔ IsIntegral (Algebra.adjoin k {t}) x := by
  unfold exists_seq_lift_with_algebraic_extension
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem mem_residue_set_of_plane_le (t : K) : t ∈ exists_seq_lift_with_algebraic_extension k t :=
  algebraic_over_adjoin.mpr (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
    (x := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩))

theorem pole_eq_reduction_inv {t : K} (exc_101 : t ≠ 0) (m : ℕ) : bounded_degree_values k t m =
    (exists_seq_lift_with_algebraic_extension k t).toSubmodule ⊓ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  apply le_antisymm
  · rw [bounded_degree_values, Submodule.span_le]
    rintro f ⟨h1, h2⟩
    refine ⟨algebraic_over_adjoin.mpr h1, (mem_map_mul_left_iff (pow_ne_zero _ exc_101)).mpr ?_⟩
    rw [← div_eq_inv_mul]
    exact algebraic_over_adjoin.mpr h2
  · rintro f ⟨h1, h2⟩
    apply Submodule.subset_span
    refine ⟨algebraic_over_adjoin.mp h1, ?_⟩
    rw [div_eq_inv_mul]
    exact algebraic_over_adjoin.mp ((mem_map_mul_left_iff (pow_ne_zero _ exc_101)).mp h2)

section
variable {t : K} (exc_101 : t ≠ 0)
include exc_101

theorem mul_mem_shifted_submodule {m : ℕ} {b x : K} (hb : b ∈ exists_seq_lift_with_algebraic_extension k t⁻¹)
    (hx : x ∈ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    b * x ∈ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  rw [mem_map_mul_left_iff (pow_ne_zero _ exc_101)] at hx ⊢
  rw [mul_left_comm]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem hb hx)

theorem mul_pow_submodule_mono {m m' : ℕ} (h : m ≤ m') :
    (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
      (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m')) := by
  have hs : ∀ j : ℕ, (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ j)) ≤
      (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ (j + 1))) := by
    intro j x hx
    rw [mem_map_mul_left_iff (pow_ne_zero _ exc_101)] at hx ⊢
    have : (t ^ (j + 1))⁻¹ * x = t⁻¹ * ((t ^ j)⁻¹ * x) := by
      rw [pow_succ, mul_inv, mul_comm (t ^ j)⁻¹, mul_assoc]
    rw [this]
    exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (mem_residue_set_of_plane_le _) hx)
  exact monotone_nat_of_le_succ hs h

theorem adjoin_le_scaled_inverse_adjoin (m : ℕ) : (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule ≤
    (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  intro x hx
  rw [mem_map_mul_left_iff (pow_ne_zero _ exc_101), ← inv_pow]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (pow_mem (mem_residue_set_of_plane_le _) _) hx)

omit exc_101 in
theorem sum_filtration_increments_mono (m : ℕ) : (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
    (exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule := by
  rintro x ⟨b, hb, rfl⟩
  exact (Subalgebra.mem_toSubmodule _).mpr
    (mul_mem (pow_mem (Algebra.mem_sup_left (mem_residue_set_of_plane_le t)) _) (Algebra.mem_sup_right hb))

theorem shifted_submodule_rank_bound (n : ℕ) (hn : Module.rank k (Quot (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n) (m : ℕ) :
    Module.rank k (Quot ((exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)))
      (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule) = ((m * n : ℕ) : Cardinal) := by
  induction m with
  | zero =>
    rw [exists_rank_bound_of_valuation_le]
    · simp
    · intro x hx
      rw [mem_map_mul_left_iff (pow_ne_zero _ exc_101)] at hx
      simpa using hx
  | succ m ih =>
    rw [finrank_translate_le_add_one (adjoin_le_scaled_inverse_adjoin exc_101 m) (mul_pow_submodule_mono exc_101 (Nat.le_succ m)), ih]
    have is_unit_of_matrix_base_change : Module.rank k (Quot ((exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ (m + 1)))) ((exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ m)))) = n := by
      rw [← hn]
      symm
      refine rank_map_eq_of_equivariance (LinearMap.mulLeft k (t ^ (m + 1))) ?_ rfl ?_
      · intro a b hab
        exact mul_left_cancel₀ (pow_ne_zero _ exc_101) hab
      · ext x
        rw [mem_map_mul_left_iff (pow_ne_zero _ exc_101), mem_map_mul_left_iff (inv_ne_zero exc_101),
          mem_map_mul_left_iff (pow_ne_zero _ exc_101)]
        have : t⁻¹⁻¹ * ((t ^ (m + 1))⁻¹ * x) = (t ^ m)⁻¹ * x := by
          rw [inv_inv, ← mul_assoc, pow_succ, mul_inv, mul_comm (t ^ m)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ exc_101, one_mul]
        rw [this]
    rw [is_unit_of_matrix_base_change]
    push_cast
    ring

end

end field_condition_holds

namespace field_condition_holds

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuation_overring_place_criterion {t : K}
    (h2 : ∀ W : ValuationSubring K, Over k W → ((exists_seq_lift_with_algebraic_extension k t : Set K) ⊆ W ↔ t ∈ W))
    (h2' : ∀ W : ValuationSubring K, Over k W → ((exists_seq_lift_with_algebraic_extension k t⁻¹ : Set K) ⊆ W ↔ t⁻¹ ∈ W))
    (hPl : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f)
    (hc : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    (exists_seq_lift_with_algebraic_extension k t).toSubmodule ⊓ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule = k ∙ (1 : K) := by
  apply le_antisymm
  · rintro f ⟨h0, h1⟩
    have szp_100 : ∀ W : ValuationSubring K, Over k W → f ∈ W := by
      intro W hW
      rcases W.mem_or_inv_mem t with h | h
      · exact (h2 W hW).mpr h h0
      · exact (h2' W hW).mpr h h1
    obtain ⟨c, hc'⟩ := hc f ((hPl f).mp szp_100)
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, mul_one, hc']⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨one_mem (exists_seq_lift_with_algebraic_extension k t), one_mem (exists_seq_lift_with_algebraic_extension k t⁻¹)⟩

theorem algebraic_function_field_comparison {t : K} (exc_101 : t ≠ 0)
    [Module.Finite k (Quot (exists_seq_lift_with_algebraic_extension k t).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t)))]
    (h3 : ∀ f, f ∈ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ exists_seq_lift_with_algebraic_extension k t)
    (h_loc_24669 : ∀ f, f ∈ exists_seq_lift_with_algebraic_extension k t⁻¹ ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹⁻¹ ↔ ∃ n : ℕ, t⁻¹ ^ n * f ∈ exists_seq_lift_with_algebraic_extension k t⁻¹) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → (exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule ≤
      (exists_seq_lift_with_algebraic_extension k t).toSubmodule ⊔
        (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := k) (M := Quot (exists_seq_lift_with_algebraic_extension k t).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t)))
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (s i)
  have hM : ∀ i, ∃ n : ℕ,
      (y i : K) ∈ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ n)) := by
    intro i
    obtain ⟨n, hn⟩ := (h_loc_24669 (y i)).mp (by rw [inv_inv]; exact Algebra.mem_sup_right (y i).2)
    refine ⟨n, (mem_map_mul_left_iff (pow_ne_zero _ exc_101)).mpr ?_⟩
    rw [← inv_pow]
    exact hn
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm => ?_⟩
  have hy' : ∀ i, (y i : K) ∈ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) :=
    fun i => mul_pow_submodule_mono exc_101 ((Finset.le_sup (Finset.mem_univ i)).trans hm) (hM i)
  have key : ∀ j : ℕ, ∀ x ∈ exists_seq_lift_with_algebraic_extension k t, t⁻¹ ^ j * x ∈ (exists_seq_lift_with_algebraic_extension k t).toSubmodule ⊔
      (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul]
      exact Submodule.mem_sup_left hx
    | succ j ih =>
      intro x hx
      have hx' : Submodule.Quotient.mk (p := ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map
          (LinearMap.mulLeft k t)).submoduleOf (exists_seq_lift_with_algebraic_extension k t).toSubmodule)
          (⟨x, hx⟩ : (exists_seq_lift_with_algebraic_extension k t).toSubmodule) ∈ span k (Set.range s) := by
        rw [hs]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
      have hdiff : (⟨x, hx⟩ : (exists_seq_lift_with_algebraic_extension k t).toSubmodule) - ∑ i, c i • y i ∈
          ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t)).submoduleOf
            (exists_seq_lift_with_algebraic_extension k t).toSubmodule := by
        rw [← Submodule.Quotient.eq, ← hc, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hy]
      obtain ⟨x1, hx1, h_loc_13720⟩ := hdiff
      have hxe : x = ∑ i, c i • (y i : K) + t * x1 := by
        have h := h_loc_13720
        simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul] at h
        linear_combination -h
      rw [hxe, mul_add, Finset.mul_sum]
      refine add_mem (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_)) ?_
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (mul_mem_shifted_submodule exc_101 (pow_mem (mem_residue_set_of_plane_le _) _) (hy' i))
      · have : t⁻¹ ^ (j + 1) * (t * x1) = t⁻¹ ^ j * x1 := by
          rw [pow_succ, mul_assoc, ← mul_assoc t⁻¹ t x1, inv_mul_cancel₀ exc_101, one_mul]
        rw [this]
        exact ih x1 hx1
  intro f hf
  obtain ⟨n, hn⟩ := (h3 f).mp hf
  have : f = t⁻¹ ^ n * (t ^ n * f) := by
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ exc_101), one_mul]
  rw [this]
  exact key n _ hn

end field_condition_holds

namespace field_condition_holds

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem count_1 {t : K} (exc_101 : t ≠ 0) (n : ℕ)
    (hn : Module.rank k (Quot (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n)
    (h_lt_325 : Module.rank k ↥((exists_seq_lift_with_algebraic_extension k t).toSubmodule ⊓ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule) = 1)
    (m : ℕ) (hm : (exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule ≤
      (exists_seq_lift_with_algebraic_extension k t).toSubmodule ⊔ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    FiniteDimensional k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)) ∧
      finrank k (bounded_degree_values k t m) + finrank k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)) = m * n + 1 := by
  have h5 := shifted_submodule_rank_bound exc_101 n hn m
  have h_loc_24951 := adjoin_le_scaled_inverse_adjoin exc_101 (k := k) m
  have hle_118 := sum_filtration_increments_mono (k := k) (t := t) m
  rw [pole_eq_reduction_inv exc_101 m]
  unfold H
  set constantZero_1 := (exists_seq_lift_with_algebraic_extension k t).toSubmodule with hB0
  set vector_submodule_of_matrix := (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule with hB1
  set P := vector_submodule_of_matrix.map (LinearMap.mulLeft k (t ^ m)) with hP
  have h_ne_155 : constantZero_1 ≤ (exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule := fun x hx => Algebra.mem_sup_left hx
  have h_loc_20682 : vector_submodule_of_matrix ≤ (exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule :=
    fun x hx => Algebra.mem_sup_right hx
  have hsup : P ⊔ (constantZero_1 ⊔ vector_submodule_of_matrix) = (exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule :=
    le_antisymm (sup_le hle_118 (sup_le h_ne_155 h_loc_20682))
      (hm.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
  have orbit_height : P ⊓ constantZero_1 ⊔ vector_submodule_of_matrix = P ⊓ (constantZero_1 ⊔ vector_submodule_of_matrix) := inf_sup_assoc_of_le constantZero_1 h_loc_24951
  have h1 := finrank_translate_le_add_one (le_sup_right : vector_submodule_of_matrix ≤ P ⊓ constantZero_1 ⊔ vector_submodule_of_matrix) (sup_le inf_le_left h_loc_24951)
  have h2 := rank_quot_inf_eq_rank_sup_quot P (constantZero_1 ⊔ vector_submodule_of_matrix)
  rw [hsup] at h2
  have h3 := (rank_quot_inf_eq_rank_sup_quot (P ⊓ constantZero_1) vector_submodule_of_matrix).symm
  have hinf : P ⊓ constantZero_1 ⊓ vector_submodule_of_matrix = constantZero_1 ⊓ vector_submodule_of_matrix := by
    rw [inf_assoc]
    exact inf_eq_right.mpr (inf_le_right.trans h_loc_24951)
  rw [hinf] at h3
  have h4 := rank_eq_rank_quot_add_rank (le_inf (inf_le_right.trans h_loc_24951) inf_le_left : constantZero_1 ⊓ vector_submodule_of_matrix ≤ P ⊓ constantZero_1)
  rw [orbit_height] at h1
  rw [orbit_height] at h3
  rw [h5, h2, h3] at h1
  rw [h_lt_325] at h4
  have hlt := Cardinal.add_lt_aleph0_iff.mp (by rw [← h1]; exact Cardinal.natCast_lt_aleph0)
  have h_loc_6203 := Module.rank_lt_aleph0_iff.mp hlt.1
  have hQf := Module.rank_lt_aleph0_iff.mp hlt.2
  have h_finite_79 : FiniteDimensional k ↥(P ⊓ constantZero_1) := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [h4]
    exact Cardinal.add_lt_aleph0 hlt.2 Cardinal.one_lt_aleph0
  refine ⟨h_loc_6203, ?_⟩
  rw [inf_comm]
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h1
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h4
  norm_cast at h1 h4
  omega

end field_condition_holds

theorem field_condition_holds : reduction_at_place_of_model_hypotheses := by
  intro _ h_loc_3615 h_arg_685 hPl k K _ _ _ _ h_loc_12620 h_mem_1663 t ht
  have exc_101 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hti : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨hfd, -, -⟩ := h_loc_3615 k K h_loc_12620
  have := hfd t ht
  obtain ⟨-, h2, h3, -, h5⟩ := h_arg_685 k K h_loc_12620 t ht
  obtain ⟨-, h2', h_loc_24669, -, h_le_825⟩ := h_arg_685 k K h_loc_12620 t⁻¹ hti
  obtain ⟨-, hP2, -, -⟩ := hPl k K h_loc_12620
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
  rw [hadj] at h_le_825
  have hnpos : 0 < Module.finrank (IntermediateField.adjoin k {t}) K := Module.finrank_pos
  have := Module.finite_of_finrank_pos (h5 ▸ hnpos)
  have := Module.finite_of_finrank_pos (h_le_825 ▸ hnpos)
  have hn : Module.rank k (Quot (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule
      ((exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) =
      Module.finrank (IntermediateField.adjoin k {t}) K := by
    rw [← Module.finrank_eq_rank, h_le_825]
  have h_lt_325 : Module.rank k ↥((exists_seq_lift_with_algebraic_extension k t).toSubmodule ⊓ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule) = 1 := by
    rw [field_condition_holds.valuation_overring_place_criterion h2 h2' hP2 h_mem_1663.2, ← Module.finrank_eq_rank,
      finrank_span_singleton one_ne_zero, Nat.cast_one]
  obtain ⟨m0, hm0⟩ := field_condition_holds.algebraic_function_field_comparison exc_101 h3 h_loc_24669
  refine ⟨(field_condition_holds.count_1 exc_101 _ hn h_lt_325 m0 (hm0 m0 le_rfl)).1, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨m0, fun m hm => (field_condition_holds.count_1 exc_101 _ hn h_lt_325 m (hm0 m hm)).2⟩

end w_arith.SmoothCurve_1
