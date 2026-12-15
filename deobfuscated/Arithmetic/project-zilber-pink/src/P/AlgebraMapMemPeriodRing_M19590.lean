module
public import P.ExistsScalarPreimage_M00352
public import P.HasDerivAtAffineLine_M88450
public import P.ThetaCoordinateEvaluation_M90780
public import P.AevalScaledAlgebraMapOfHomogeneous_M44348
public import P.MemErrorCutoffSucc_M25607
public import P.PeriodAlgebraMapNeZero_M47808

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1

abbrev linear_independence_space (g : ℕ) := FractionRing (polynomial_index_space_1 g)

abbrev period_fraction_algebra (g : ℕ) : Algebra (linear_independence_space g) (period_scalar_algebra g) := (period_fraction_map g).toAlgebra

abbrev period_scalar_module (g : ℕ) : Module (linear_independence_space g) (period_scalar_algebra g) := (period_fraction_algebra g).toModule

abbrev period_scalar_action (g : ℕ) : SMul (linear_independence_space g) (period_scalar_algebra g) := (period_fraction_algebra g).toSMul

attribute [local instance 2000] period_fraction_algebra period_scalar_module period_scalar_action

theorem period_smul_eq_mul (z : linear_independence_space g) (x : period_scalar_algebra g) : z • x = period_fraction_map g z * x := rfl

theorem PeriodCoefficientAlgebra.algebra_map_mem_period_ring {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (T : PeriodCoefficientAlgebra g M c B) (b : B) : algebraMap B (period_scalar_algebra g) b ∈ period_subfield g := by
  obtain ⟨z, hz⟩ := T.mem_range b
  exact ⟨z, hz⟩

def products_of_length_le (M m : ℕ) : Set (period_scalar_algebra g) :=
  Set.range fun β : Fin m → Der_100 g M => ∏ j, period_scalar_of_rank_data_1 M (β j)

abbrev witt_weight_submodule_3 (M m : ℕ) : Submodule (linear_independence_space g) (period_scalar_algebra g) :=
  Submodule.span (linear_independence_space g) (products_of_length_le (g := g) M m)

theorem weighted_period_submodule_criterion {M n : ℕ} {r z : period_scalar_algebra g} (hr : r ∈ period_subfield g)
    (hz : z ∈ witt_weight_submodule_3 (g := g) M n) : r * z ∈ witt_weight_submodule_3 (g := g) M n := by
  obtain ⟨w, rfl⟩ := hr
  exact Submodule.smul_mem _ w hz

theorem PeriodCoefficientAlgebra.period_coefficient_membership {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (T : PeriodCoefficientAlgebra g M c B) {m : ℕ} {x : period_scalar_algebra g} (hx : x ∈ local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) m) :
    x ∈ witt_weight_submodule_3 (g := g) M m := by
  have hmul : ∀ (a : Der_100 g M) (n : ℕ) (z : period_scalar_algebra g), z ∈ witt_weight_submodule_3 (g := g) M n →
      period_scalar_of_rank_data_1 M a * z ∈ witt_weight_submodule_3 (g := g) M (n + 1) := by
    intro a n z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨β, rfl⟩ := hw
      exact Submodule.subset_span ⟨Fin.cons a β, by simp [Fin.prod_univ_succ]⟩
    | zero => simp
    | add u v _ _ hu wed_100 => rw [mul_add]; exact add_mem hu wed_100
    | smul r u _ hu => rw [period_smul_eq_mul, mul_left_comm]; exact weighted_period_submodule_criterion ⟨r, rfl⟩ hu
  unfold local_sq_error_cutoff_estimate at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h1 := weighted_period_submodule_criterion (T.algebra_map_mem_period_ring r)
      (Submodule.subset_span (⟨Fin.elim0, by simp⟩ : (1 : period_scalar_algebra g) ∈ products_of_length_le (g := g) M 0))
    rwa [mul_one] at h1
  | add u v i _ _ hu wed_100 => exact add_mem hu wed_100
  | mem_mul w hw i z _ hz =>
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hmul a i z hz
    | zero => simp
    | add u v _ _ hu wed_100 => rw [add_mul]; exact add_mem hu wed_100
    | smul r u _ hu =>
      rw [smul_mul_assoc, Algebra.smul_def]
      exact weighted_period_submodule_criterion (T.algebra_map_mem_period_ring r) hu

theorem card_le_of_independent_mem_span {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {ι : Type} [Fintype ι]
    {v : ι → period_scalar_algebra g} (wed_100 : LinearIndependent (linear_independence_space g) v)
    (hmem : ∀ i, v i ∈ witt_weight_submodule_3 (g := g) M m) : Fintype.card ι ≤ (m * M ^ 2) ^ g := by
  classical
  obtain ⟨b, h_le_3715, hlo_136, hb⟩ := exists_linearIndependent (linear_independence_space g) (products_of_length_le (g := g) M m)
  have key : ∀ t : Finset (period_scalar_algebra g), (t : Set (period_scalar_algebra g)) ⊆ b → t.card ≤ (m * M ^ 2) ^ g := by
    intro t ht
    by_contra hlt
    choose β hβ using fun z : t => h_le_3715 (ht z.2)
    obtain ⟨q, hq, hrel⟩ := exists_theta_product_relation hM hm (by rw [Fintype.card_coe]; omega) β
    have h_loc_14617 : ∑ z : t, algebraMap (polynomial_index_space_1 g) (linear_independence_space g) (q z) • (z : period_scalar_algebra g) = 0 := by
      have h := congrArg (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g)) hrel
      simp only [map_sum, map_mul, map_prod, map_zero, polynomial_map_eq_period_map] at h
      rw [← h]
      exact Finset.sum_congr rfl fun z _ => by rw [period_smul_eq_mul, period_map_algebra_map_1, ← hβ z]; rfl
    have h0 := Fintype.linearIndependent_iff.1 (hb.comp (fun z : t => (⟨(z : period_scalar_algebra g), ht z.2⟩ : b))
      fun z z' h => Subtype.ext (congrArg Subtype.val h :)) _ h_loc_14617
    exact hq (funext fun z => IsFractionRing.injective (polynomial_index_space_1 g) (linear_independence_space g) ((h0 z).trans (map_zero _).symm))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m * M ^ 2) ^ g + 1)
    have := key t ht
    omega
  have := hfin.fintype
  have h := linearIndependent_le_span' v wed_100 b (by rintro _ ⟨i, rfl⟩; rw [hlo_136]; exact hmem i)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  exact h.trans (by simpa [Set.toFinset_card] using key b.toFinset (by simp))

theorem weighted_submodule_membership {M m : ℕ} {x : period_scalar_algebra g} (hx : x ∈ witt_weight_submodule_3 (g := g) M m) :
    ∃ q : polynomial_index_space_1 g, q ≠ 0 ∧ ∃ F : matrix_index_family_3 g, matrix_family_condition m F ∧
      algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F = period_algebra_map g q * x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    refine ⟨1, one_ne_zero, ∏ j, theta_period_value M (β j), ?_, by rw [map_one, one_mul, map_prod]; rfl⟩
    simpa using weight_prod Finset.univ _ fun j => theta_period_weight_one M (β j)
  | zero => exact ⟨1, one_ne_zero, 0, zero_has_weight m, by simp⟩
  | add u v _ _ hu wed_100 =>
    obtain ⟨q, hq, F, hF, h_mem_1520⟩ := hu
    obtain ⟨q', hq', F', hF', h_loc_15202⟩ := wed_100
    refine ⟨q * q', mul_ne_zero hq hq', polynomial_algebra_map g q' * F + polynomial_algebra_map g q * F', ?_, ?_⟩
    · simpa using ((polynomial_algebra_map_degree_zero q').mul hF).add ((polynomial_algebra_map_degree_zero q).mul hF')
    · rw [map_add, map_mul, map_mul, h_mem_1520, h_loc_15202, polynomial_map_eq_period_map, polynomial_map_eq_period_map, map_mul]
      ring
  | smul r u _ hu =>
    obtain ⟨q, hq, F, hF, h_mem_1520⟩ := hu
    obtain ⟨a, b, hb, hab⟩ := exists_period_denominator (g := g) ⟨r, rfl⟩
    refine ⟨b * q, mul_ne_zero hb hq, polynomial_algebra_map g a * F, by simpa using (polynomial_algebra_map_degree_zero a).mul hF, ?_⟩
    rw [map_mul, h_mem_1520, polynomial_map_eq_period_map, period_smul_eq_mul, ← hab, map_mul]
    ring

section indexed_field_extension_principle

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
  (P : GeneratingPointData B (Der_100 g M) g (period_scalar_of_rank_data_1 (g := g) M))
  (hd : ∀ j f, P.deriv j f = period_coord_derivation j f) (hcov : P.index_eq = period_generator M)
  (hvol : P.volume = period_scalar_1 g c)

include hcov hvol in
theorem indexed_polynomial_mem (E : Fin g → Der_100 g M) (i j : Fin g) :
    P.polynomial_list_entry E i j ∈ period_subfield g := by
  rw [GeneratingPointData.polynomial_list_entry, hvol, hcov]
  refine mul_mem (mul_mem (natCast_mem _ c) (period_algebra_map_mem _)) (det_mem_subfield_1 _ _ fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact period_algebra_map_mem _

include hd in
theorem field_eq_sum_coord_deriv (E : Fin g → Der_100 g M) (i : Fin g) (x : period_scalar_algebra g) :
    P.field E i x = ∑ j, P.polynomial_list_entry E i j * period_coord_derivation j x := by
  simp [GeneratingPointData.field, hd]

include hd hcov hvol in
theorem field_mem_period_scalar_subring (E : Fin g → Der_100 g M) (i : Fin g) {x : period_scalar_algebra g}
    (hx : x ∈ period_scalar_subring g) : P.field E i x ∈ period_scalar_subring g := by
  rw [field_eq_sum_coord_deriv P hd]
  exact sum_mem fun j _ => mul_mem (generator_mem_and_fixed (indexed_polynomial_mem P hcov hvol E i j)).1
    (derivation_mem_period_subring j hx)

include hd in
theorem field_mul_scalar (E : Fin g → Der_100 g M) (i : Fin g) {r : period_scalar_algebra g} (hr : r ∈ period_subfield g)
    (x : period_scalar_algebra g) : P.field E i (r * x) = r * P.field E i x := by
  obtain ⟨z, rfl⟩ := hr
  have h0 : P.field E i (period_fraction_map g z) = 0 := by simp [field_eq_sum_coord_deriv P hd, period_derivation_fraction_eq_zero]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

include hd in
theorem minor_mul_coordinate_derivation (E : Fin g → Der_100 g M) (j : Fin g) (x : period_scalar_algebra g) :
    algebraMap B (period_scalar_algebra g) (P.minor E) * period_coord_derivation j x = ∑ i, P.index_eq (E i) j * P.field E i x := by
  set A := Matrix.of fun i j => P.index_eq (E i) j with hA
  have key : ∀ k, ∑ i, P.index_eq (E i) j * P.polynomial_list_entry E i k =
      P.volume * A.det * (1 : Matrix (Fin g) (Fin g) (period_scalar_algebra g)) k j := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GeneratingPointData.polynomial_list_entry, Matrix.adjugate_apply, hA, Matrix.of_apply]
    ring
  simp_rw [field_eq_sum_coord_deriv P hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, key, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.matrix_strict_bound]
  rfl

def iterated_period_operator_1 (E : Fin g → Der_100 g M) (l : List (Fin g)) (x : period_scalar_algebra g) : period_scalar_algebra g :=
  l.foldr (fun i h => P.field E i h) x

theorem iterate_field_append_singleton (E : Fin g → Der_100 g M) (l : List (Fin g)) (i : Fin g)
    (x : period_scalar_algebra g) : iterated_period_operator_1 P E (l ++ [i]) x = iterated_period_operator_1 P E l (P.field E i x) := by
  simp [iterated_period_operator_1, List.foldr_append]

theorem iterated_field_sum (E : Fin g → Der_100 g M) (l : List (Fin g)) {ι : Type} (s : Finset ι)
    (f : ι → period_scalar_algebra g) : iterated_period_operator_1 P E l (∑ k ∈ s, f k) = ∑ k ∈ s, iterated_period_operator_1 P E l (f k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (map_sum _ _ _)

include hd in
theorem iterated_field_mul (E : Fin g → Der_100 g M) (l : List (Fin g)) {r : period_scalar_algebra g}
    (hr : r ∈ period_subfield g) (x : period_scalar_algebra g) : iterated_period_operator_1 P E l (r * x) = r * iterated_period_operator_1 P E l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (field_mul_scalar P hd E i hr _)

include hd hcov hvol in
theorem iterated_field_mem_period_scalar_subring (E : Fin g → Der_100 g M) (l : List (Fin g)) {x : period_scalar_algebra g}
    (hx : x ∈ period_scalar_subring g) : iterated_period_operator_1 P E l x ∈ period_scalar_subring g := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact field_mem_period_scalar_subring P hd hcov hvol E i ih

include hd hcov hvol in
theorem coordinate_vanishing_of_field_vanishing {E : Fin g → Der_100 g M} (hμ : algebraMap B (period_scalar_algebra g) (P.minor E) ≠ 0)
    (h_le_6242 : algebraMap B (period_scalar_algebra g) (P.minor E) ∈ period_subfield g) {h : period_scalar_algebra g} (hh : h ∈ period_scalar_subring g)
    (hV : ∀ l, period_scalar_transform (iterated_period_operator_1 P E l h) = 0) (l : List (Fin g)) :
    iterated_period_operator l h ∈ period_scalar_subring g ∧ ∀ l', period_scalar_transform (iterated_period_operator_1 P E l' (iterated_period_operator l h)) = 0 := by
  induction l with
  | nil => exact ⟨hh, hV⟩
  | cons j l ih =>
    obtain ⟨hz, hW⟩ := ih
    refine ⟨derivation_mem_period_subring j hz, fun l' => ?_⟩
    set μ := algebraMap B (period_scalar_algebra g) (P.minor E)
    have h_loc_16179 : ∀ i, μ⁻¹ * P.index_eq (E i) j ∈ period_subfield g := fun i =>
      mul_mem (inv_mem h_le_6242) (by rw [hcov]; exact period_algebra_map_mem _)
    have hmem : ∀ i, iterated_period_operator_1 P E l' (P.field E i (iterated_period_operator l h)) ∈ period_scalar_subring g := fun i =>
      iterated_field_mem_period_scalar_subring P hd hcov hvol E l' (field_mem_period_scalar_subring P hd hcov hvol E i hz)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : period_coord_derivation j (iterated_period_operator l h) = ∑ i, (μ⁻¹ * P.index_eq (E i) j) * P.field E i (iterated_period_operator l h) := by
      rw [← inv_mul_cancel_left₀ hμ (period_coord_derivation j _), minor_mul_coordinate_derivation P hd, Finset.mul_sum]
      simp_rw [mul_assoc]
    show period_scalar_transform (iterated_period_operator_1 P E l' (period_coord_derivation j (iterated_period_operator l h))) = 0
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, iterated_field_sum, Finset.sum_congr rfl fun i _ => iterated_field_mul P hd E l' (h_loc_16179 i) _,
      matrix_coordinate_sum _ _ fun i _ => mul_mem (generator_mem_and_fixed (h_loc_16179 i)).1 (hmem i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [period_projection_mul_1 (generator_mem_and_fixed (h_loc_16179 i)).1 (hmem i), ← iterate_field_append_singleton, hW,
      mul_zero]

theorem period_span_membership (E : Fin g → Der_100 g M) (c₀ : Der_100 g M) {m : ℕ}
    {s : period_scalar_algebra g} (hs : s ∈ local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) m) (l : List (Fin g)) :
    period_scalar_of_rank_data_1 M c₀ ^ (m + 2 * l.length) * iterated_period_operator_1 P E l (s / period_scalar_of_rank_data_1 M c₀ ^ m) ∈
      local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) (m + 2 * l.length) := by
  have hy := characteristic_ideal_ne_zero (g := g) M
  induction l with
  | nil =>
    show period_scalar_of_rank_data_1 M c₀ ^ (m + 2 * 0) * (s / period_scalar_of_rank_data_1 M c₀ ^ m) ∈ _
    rwa [mul_zero, add_zero, mul_div_cancel₀ s (pow_ne_zero _ (hy c₀))]
  | cons i l ih =>
    have h1 := P.mem_error_cutoff_succ hy E i c₀ ih
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀))] at h1
    rwa [List.length_cons, show m + 2 * (l.length + 1) = m + 2 * l.length + 2 by ring]

include hd hcov hvol in
theorem weighted_mem_period_span {E : Fin g → Der_100 g M}
    (hμ : algebraMap B (period_scalar_algebra g) (P.minor E) ≠ 0) (h_le_6242 : algebraMap B (period_scalar_algebra g) (P.minor E) ∈ period_subfield g)
    {c₀ : Der_100 g M} (hc₀ : theta_constant M c₀ ≠ 0) {m : ℕ} {s : period_scalar_algebra g} (hs : s ∈ witt_weight_submodule_3 (g := g) M m)
    (h : ∀ l, period_scalar_transform (period_scalar_of_rank_data_1 M c₀ ^ (m + 2 * l.length) *
      iterated_period_operator_1 P E l (s / period_scalar_of_rank_data_1 M c₀ ^ m)) = 0) : s = 0 := by
  obtain ⟨q, hq, F, hF, hFs⟩ := weighted_submodule_membership hs
  set y₀ := period_scalar_of_rank_data_1 (g := g) M c₀ with hy₀
  have h_mem_2465 : y₀ ∈ period_scalar_subring g := algebra_map_mem_period_subring _
  have h_mem_2427 : y₀⁻¹ ∈ period_scalar_subring g := ⟨1, theta_period_value M c₀, by rwa [map_theta_period_value],
    by rw [map_one]; exact inv_mul_cancel₀ (characteristic_ideal_ne_zero M c₀)⟩
  have hfz : s / y₀ ^ m ∈ period_scalar_subring g := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ⟨F, polynomial_algebra_map g q, by rwa [coordinate_map_left_inverse], by rw [polynomial_map_eq_period_map, hFs, mul_comm]⟩
      (pow_mem h_mem_2427 m)
  have hV : ∀ l, period_scalar_transform (iterated_period_operator_1 P E l (s / y₀ ^ m)) = 0 := fun l => by
    have h1 := h l
    rw [period_projection_mul_1 (pow_mem h_mem_2465 _) (iterated_field_mem_period_scalar_subring P hd hcov hvol E l hfz), hy₀, period_scalar_of_rank_data_1,
      ← map_pow, period_map_eq_coordinate_map, map_pow, map_theta_period_value] at h1
    exact (mul_eq_zero.1 h1).resolve_left (period_algebra_map_ne_zero (pow_ne_zero _ hc₀))
  have e : algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F = (period_algebra_map g q * y₀ ^ m) * (s / y₀ ^ m) := by
    rw [hFs, mul_assoc, mul_div_cancel₀ s (pow_ne_zero _ (characteristic_ideal_ne_zero M c₀))]
  have hqz : period_algebra_map g q ∈ period_scalar_subring g := algebra_map_mem_period_subring (polynomial_algebra_map g q)
  have hF0 : F = 0 := map_iterated_coordinate_derivation hF fun l => by
    have h2 := iterate_vanish_mul (mul_mem hqz (pow_mem h_mem_2465 m)) hfz
      (fun l => (coordinate_vanishing_of_field_vanishing P hd hcov hvol hμ h_le_6242 hfz hV l).2 []) l
    rw [← e, map_iterated_coordinate_derivation_1, period_map_eq_coordinate_map] at h2
    exact period_algebra_map_injective (h2.trans (map_zero _).symm)
  rw [hF0, map_zero] at hFs
  exact (mul_eq_zero.1 hFs.symm).resolve_left (period_algebra_map_ne_zero hq)

end indexed_field_extension_principle

section Bound

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]

def PeriodCoefficientAlgebra.period_coefficient_subalgebra (T : PeriodCoefficientAlgebra g M c B) : Subalgebra B (period_scalar_algebra g) where
  carrier := {x | x ∈ period_scalar_subring g ∧ period_scalar_transform x ∈ Set.range (algebraMap B (period_scalar_algebra g))}
  mul_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨mul_mem hx hx', b * b', by rw [period_projection_mul_1 hx hx', map_mul, hb, hb']⟩
  add_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨add_mem hx hx', b + b', by rw [matrix_operator_add hx hx', map_add, hb, hb']⟩
  algebraMap_mem' b := by
    obtain ⟨h1, h2⟩ := generator_mem_and_fixed (T.algebra_map_mem_period_ring b)
    exact ⟨h1, b, h2.symm⟩

theorem PeriodCoefficientAlgebra.period_span_power_bound (T : PeriodCoefficientAlgebra g M c B) (n : ℕ) :
    local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) n ≤ Subalgebra.toSubmodule T.period_coefficient_subalgebra := by
  have hy : ∀ a, period_scalar_of_rank_data_1 (g := g) M a ∈ T.period_coefficient_subalgebra := fun a =>
    ⟨algebra_map_mem_period_subring _, T.null a, by
      rw [period_scalar_of_rank_data_1, period_map_eq_coordinate_map, map_theta_period_value, T.local_polynomial_eq]⟩
  induction n with
  | zero => rw [local_sq_error_cutoff_estimate, pow_zero, Submodule.one_le]; exact T.period_coefficient_subalgebra.one_mem
  | succ n ih =>
    rw [local_sq_error_cutoff_estimate, pow_succ', Submodule.mul_le]
    exact fun u hu v wed_100 => T.period_coefficient_subalgebra.mul_mem
      ((Submodule.span_le (p := Subalgebra.toSubmodule T.period_coefficient_subalgebra)).2 (Set.range_subset_iff.2 hy) hu) (ih wed_100)

theorem PeriodCoefficientAlgebra.independent_period_family_bound (hM : 0 < M) (h2 : 2 ∣ M) (T : PeriodCoefficientAlgebra g M c B) {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι → period_scalar_algebra g} (wed_100 : LinearIndependent B v)
    (hmem : ∀ i, v i ∈ local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) m) : LinearIndependent (linear_independence_space g) v := by
  classical
  have : IsDomain B := T.injective.isDomain
  obtain ⟨P, hd, hcov, hvol, stable_subspace_of_commuting_span⟩ := T.exists_period_derivation_model hM h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, T.null c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T.polynomial_data_eq_1 (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨a, -, rfl⟩; exact hn a)).symm.trans h1)
  obtain ⟨E, hE⟩ : ∃ E, T.minor E ≠ 0 := by
    by_contra hn
    push Not at hn
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact hn E)).symm.trans T.ideal_matrix_eq)
  have hθ : theta_constant M c₀ ≠ 0 := fun h0 => hc₀ (T.injective (by rw [T.local_polynomial_eq, h0, map_zero, map_zero]))
  have hμ : algebraMap B (period_scalar_algebra g) (P.minor E) ≠ 0 := by
    rw [stable_subspace_of_commuting_span]
    exact fun h0 => hE (T.injective (h0.trans (map_zero _).symm))
  set y₀ := period_scalar_of_rank_data_1 (g := g) M c₀
  have com_102 : ∀ l i, y₀ ^ (m + 2 * l.length) * iterated_period_operator_1 P E l (v i / y₀ ^ m) ∈ T.period_coefficient_subalgebra :=
    fun l i => T.period_span_power_bound _ (period_span_membership P E c₀ (hmem i) l)
  have coefficient_linear_map_3 : ∀ z : ι → period_scalar_algebra g, (∀ i, z i ∈ period_subfield g) → ∀ l,
      period_scalar_transform (y₀ ^ (m + 2 * l.length) * iterated_period_operator_1 P E l ((∑ i, z i * v i) / y₀ ^ m)) =
        ∑ i, z i * period_scalar_transform (y₀ ^ (m + 2 * l.length) * iterated_period_operator_1 P E l (v i / y₀ ^ m)) := by
    intro z hz l
    have hz' := fun i => generator_mem_and_fixed (hz i)
    rw [Finset.sum_div, iterated_field_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => by
      rw [mul_div_assoc, iterated_field_mul P hd E l (hz i), mul_left_comm],
      matrix_coordinate_sum _ _ fun i _ => mul_mem (hz' i).1 (com_102 l i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [period_projection_mul_1 (hz' i).1 (com_102 l i).1, (hz' i).2]
  choose w hw using fun (l : List (Fin g)) (i : ι) => (com_102 l i).2
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  by_contra hi₀
  obtain ⟨b, ⟨i₁, -, hb⟩, h_arg_2525⟩ := descend_linear_relation T.injective Finset.univ (fun i l => w l i)
    (fun i => period_fraction_map g (a i)) ⟨i₀, Finset.mem_univ _, (map_ne_zero _).2 hi₀⟩ fun l => by
      simp_rw [hw]
      rw [← coefficient_linear_map_3 _ (fun i => ⟨a i, rfl⟩) l, show ∑ i, period_fraction_map g (a i) * v i = 0 from ha, zero_div,
        show iterated_period_operator_1 P E l 0 = 0 by simpa using iterated_field_sum P E l (∅ : Finset (Fin 1)) fun _ => 0, mul_zero]
      simpa using period_map_eq_coordinate_map (g := g) 0
  refine hb (Fintype.linearIndependent_iff.1 wed_100 b ?_ i₁)
  simp only [Algebra.smul_def]
  refine weighted_mem_period_span P hd hcov hvol hμ (T.algebra_map_mem_period_ring _) hθ
    (sum_mem fun i _ => weighted_period_submodule_criterion (T.algebra_map_mem_period_ring _) (T.period_coefficient_membership (hmem i)))
    fun l => ?_
  rw [coefficient_linear_map_3 _ (fun i => T.algebra_map_mem_period_ring _) l]
  simp_rw [← hw, ← map_mul, ← map_sum]
  rw [h_arg_2525 l, map_zero]

end Bound

theorem PeriodCoefficientAlgebra.period_span_rank_le {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : PeriodCoefficientAlgebra g M c B) {m : ℕ} (hm : 0 < m) :
    Module.rank B (local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) m) ≤ ((m * M ^ 2) ^ g : ℕ) := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one
    ((map_zero (algebraMap B (period_scalar_algebra g))).symm.trans ((congrArg _ h).trans (map_one _)))⟩⟩
  refine rank_le fun s hs => ?_
  have h := card_le_of_independent_mem_span hM hm (T.independent_period_family_bound hM h2
    (hs.map' (local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) m).subtype (Submodule.ker_subtype _)) fun i => i.1.2)
    fun i => T.period_coefficient_membership i.1.2
  rwa [Fintype.card_coe] at h

end w_arith.AbelianHeights_1
