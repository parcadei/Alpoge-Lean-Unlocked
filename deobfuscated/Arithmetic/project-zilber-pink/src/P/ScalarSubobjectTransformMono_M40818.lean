module
public import P.ScalarSubobjectTransform_M21319
public import P.DomainMul_M02695
public import P.LieRepresentationOfAdjointGeneration_M35296

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

namespace PrimeIdealMeasure_1

theorem map_add_le_sup_1 (T : Closed_1) {ι μ : Type} [Fintype ι] [Fintype μ] (g h : Matrix μ ι ℤ) (S : T.Sub ι) :
    S.map (g + h) ≤ S.map g ⊔ S.map h := by
  rw [int_102.Sub.le_iff_pointwise, int_102.Sub.val_sup_1]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  convert Submodule.add_mem_sup (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩) using 1
  funext k
  simp only [arithmeticAction_1, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem base_change_nat_smul_one {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    derivation_frame_base_change ω ((n : O) • (1 : Matrix κ κ O)) = (n : ℤ) • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  induction n with
  | zero =>
    have h := equivariant_domain_closed_under_addition ω (0 : Matrix κ κ O) 0
    rw [add_zero] at h
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, equivariant_domain_closed_under_addition, ih, equivariant_domain_map_of_growth, Nat.cast_succ, add_smul, one_smul]

theorem padic_val_prime_pow (P : Nat.Primes) (N : ℕ) :
    padicValInt P (((P : ℕ) ^ N : ℕ) : ℤ) = N := by
  have := Fact.mk P.2
  rw [padicValInt.of_nat, padicValNat.prime_pow]

theorem scalar_transform_add_le_sup {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω (a + b) S ≤ scalar_subobject_transform T ω a S ⊔ scalar_subobject_transform T ω b S := by
  classical
  simp only [scalar_subobject_transform, block_matrix_image]
  rw [add_smul, equivariant_domain_closed_under_addition]
  exact map_add_le_sup_1 T _ _ S

theorem scalar_subobject_transform_mul {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω (a * b) S = scalar_subobject_transform T ω a (scalar_subobject_transform T ω b S) := by
  classical
  simp only [scalar_subobject_transform, block_matrix_image]
  rw [int_102.Sub.ring_map_comp_compatible, ← domain_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem matrix_measure_nat_smul {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.matrix_measure_condition P) (n : ℕ) (hn : n ≠ 0)
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    scalar_subobject_transform T ω (n : O) S = T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt P n) S := by
  classical
  simp only [scalar_subobject_transform, block_matrix_image]
  rw [base_change_nat_smul_one]
  exact hT S hS n (by exact_mod_cast hn)

theorem scalar_transform_mem_collection {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    scalar_subobject_transform T ω a S ∈ T.C (κ × D) := T.matrix_mem_1 _ S hS

theorem scalar_subobject_transform_mono {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') :
    scalar_subobject_transform T ω a S ≤ scalar_subobject_transform T ω a S' := int_102.Sub.map_monomial_1 _ h

theorem scalar_transform_sup {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (S S' : T.Sub (κ × D)) :
    scalar_subobject_transform T ω a (S ⊔ S') = scalar_subobject_transform T ω a S ⊔ scalar_subobject_transform T ω a S' := int_102.Sub.subspace_correspondence_map_sup _ _ _

theorem scalar_transform_scaled {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (r : ℝ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    scalar_subobject_transform T ω a (T.exists_uniform_valuation_bound_of_is_algebraic r S) = T.exists_uniform_valuation_bound_of_is_algebraic r (scalar_subobject_transform T ω a S) :=
  (Closed_1.map_end_pow_apply r _ hS).symm

theorem scalar_transform_le_top {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (h : S ≤ T.o.pow (κ × D)) :
    scalar_subobject_transform T ω a S ≤ T.o.pow (κ × D) := valuation_descent.map_le_pow_of_le_pow _ h

theorem matrix_measure_of_mem_prime_pow {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.matrix_measure_condition P)
    {N : ℕ} {c : O} (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (ho : S ≤ T.o.pow (κ × D)) :
    scalar_subobject_transform T ω c S ≤ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hy := scalar_transform_mem_collection T ω y hS
  rw [mul_comm, ← Nat.cast_pow, scalar_subobject_transform_mul, matrix_measure_nat_smul T ω hT _ (pow_ne_zero _ P.2.ne_zero) hy,
    padic_val_prime_pow]
  exact (Closed_1.transform_le_transform_iff _ hy Closed_1.origin_mem_unit_cone_1).2 (scalar_transform_le_top T ω y ho)

theorem scalar_transform_le_power {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.matrix_measure_condition P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) {N : ℕ} {c : O}
    (hc : c * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_subobject_transform T ω c (u κ) ≤ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) := by
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  calc scalar_subobject_transform T ω c (u κ)
      ≤ scalar_subobject_transform T ω c (scalar_subobject_transform T ω (ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D))) :=
        scalar_subobject_transform_mono T ω c (le_sup_left.trans ((hu κ).2 N).le)
    _ = scalar_subobject_transform T ω (c * ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (scalar_subobject_transform T ω c (T.o.pow (κ × D))) := by
        rw [scalar_transform_sup, scalar_subobject_transform_mul, scalar_transform_scaled T ω c _ h_loc_4813]
    _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) :=
        sup_le (matrix_measure_of_mem_prime_pow T ω hT hc h_loc_4813 le_rfl)
          ((Closed_1.transform_le_transform_iff _ (scalar_transform_mem_collection T ω c h_loc_4813) h_loc_4813).2 (scalar_transform_le_top T ω c le_rfl))

end PrimeIdealMeasure_1

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open PrimeIdealMeasure_1 in
theorem submodule_condition_of_shift {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : indexed_submodule_condition T ω S) (φ : ℝ) (hle : S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_subobject_transform T ω a S ≤ scalar_subobject_transform T ω b S := by
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  have h_mem_1737 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed_1.le_of_forall_le_sup (scalar_transform_mem_collection T ω a hS) (scalar_transform_mem_collection T ω b hS) fun n => ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  have hxS : scalar_subobject_transform T ω x S ≤ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D)) :=
    calc scalar_subobject_transform T ω x S ≤ scalar_subobject_transform T ω x (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ)) := scalar_subobject_transform_mono T ω x hle
      _ = T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (scalar_subobject_transform T ω x (u κ)) := scalar_transform_scaled T ω x _ h_mem_1737
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (T.exists_uniform_valuation_bound_of_is_algebraic ((n + ⌈φ⌉₊ : ℕ) : ℝ) (T.o.pow (κ × D))) :=
          (Closed_1.transform_le_transform_iff _ (scalar_transform_mem_collection T ω x h_mem_1737) (T.iterate_mem_ratio_closure _ _ h_loc_4813)).2 (scalar_transform_le_power T ω hT hu hx)
      _ = T.exists_uniform_valuation_bound_of_is_algebraic (-φ + ((n + ⌈φ⌉₊ : ℕ) : ℝ)) (T.o.pow (κ × D)) := (Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813).symm
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D)) :=
          Closed_1.span_power_bound_antitone_1 (by push_cast; linarith [Nat.le_ceil φ]) h_loc_4813
  simp only [Closed_1.exists_group_factorization]
  calc scalar_subobject_transform T ω (b * c + x) S ≤ scalar_subobject_transform T ω (b * c) S ⊔ scalar_subobject_transform T ω x S := scalar_transform_add_le_sup T ω _ _ S
    _ ≤ scalar_subobject_transform T ω b S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D)) := by
        rw [scalar_subobject_transform_mul]
        exact sup_le_sup (scalar_subobject_transform_mono T ω b (hst c)) hxS

end com_125.Field
