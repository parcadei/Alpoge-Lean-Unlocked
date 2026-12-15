import P.DistLeOfRareResidueError_M31223
import P.SubspaceMultiplierBound_M39454
import P.ExistsJointModularModel_M03917
import P.IdealPowClassNumberIsPrincipal_M34801
import P.LocalMatrixErrorAddBound_M88399

namespace w_arith.AllDegreesForm_1
open Ari_102

theorem finite_rank_ratio_multiplier (A : DenseRationalPlaceSystem) (P : Nat.Primes) :
    ∃ r : ResidueFieldSpecialization A.toNormalizedMeasureAction (A.prime_measure_data_1 P) (prime_field_alg_closure P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (prime_field_alg_closure P)) (S : A.M.Sub ι),
      Fin_101.eta_100 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          Fin_101.eta_100 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := uniform_matrix_image_rank_bound (K' := prime_field_alg_closure P)
      (restrict_specialization (ZMod P) (prime_specialization A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def prime_field_specialization_2 (A : DenseRationalPlaceSystem) (P : Nat.Primes) :
    ResidueFieldSpecialization A.toNormalizedMeasureAction (A.prime_measure_data_1 P) (prime_field_alg_closure P) :=
  (finite_rank_ratio_multiplier A P).choose

noncomputable def _root_.Ari_102.DenseRationalPlaceSystem.transfer_subspace_degree (A : DenseRationalPlaceSystem) : DenseRationalPlaceSystem :=
  { A with
    res := fun P => (prime_field_specialization_2 A P).res
    red := fun P => (prime_field_specialization_2 A P).red
    eventually_exists_bounded_ratio_multiplier_1 := fun P => (prime_field_specialization_2 A P).eventually_exists_bounded_ratio_multiplier_1
    residue_mem_adjoin := fun P => (prime_field_specialization_2 A P).residue_mem_adjoin
    specialize_action := fun P => (prime_field_specialization_2 A P).specialize_action
    scalar_extension_subspace_comparison := fun P => (prime_field_specialization_2 A P).scalar_extension_subspace_comparison
    relation_bound_map_int_matrix := fun P => (prime_field_specialization_2 A P).relation_bound_map_int_matrix }

theorem dense_ratio_rational (A : DenseRationalPlaceSystem) : dense_rational_place_system_condition A.transfer_subspace_degree :=
  fun P _ _ _ _ t S => (finite_rank_ratio_multiplier A P).choose_spec t S

def _root_.Ari_102.SubspaceDegree.transfer_subspace_degree {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) : SubspaceDegree A.transfer_subspace_degree :=
  { d with }

theorem local_submodule_condition_holds : local_submodule_condition_1 :=
  fun ⟨A⟩ => ⟨A.transfer_subspace_degree, dense_ratio_rational A⟩

end w_arith.AllDegreesForm_1

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 int_102

section Closed
variable (T : Closed_1) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem Closed_1.mem_complexity_select {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.exi_108 (complexity_select_option ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.map_eq_comap_of_inverse_2 (inverse_selection_mul_selection e) (by simpa using inverse_selection_mul_selection e.symm)]
  exact T.matrix_mem_1 _ X hX

def model_sublattice (ι : Type) [Fintype ι] : Sublattice ((T.toint_102.exists_joint_modular_model n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def translate_subspace (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toint_102.exists_joint_modular_model n).Sub ι) : (T.toint_102.exists_joint_modular_model n).Sub ι :=
  flat.symm (T.exists_uniform_valuation_bound_of_is_algebraic t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem mem_model_sublattice_iff {A : (T.toint_102.exists_joint_modular_model n).Sub ι} : A ∈ model_sublattice T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flat_translate (t : ℝ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) : flat (translate_subspace T n t A) =
    T.exists_uniform_valuation_bound_of_is_algebraic t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_translate_lift_pow (t : ℝ) (ι : Type) [Fintype ι] :
    flat (translate_subspace T n t ((lift_subobject n T.o).pow ι)) = T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow (ι × n)) := by
  rw [flat_translate, flat_lift_pow]

omit [DecidableEq n] [Nonempty n] in
theorem coordinate_sublattice_le_model (ι : Type) [Fintype ι] : coordinate_sublattice T.toCommensurableSublatticeFamily n ι ≤ model_sublattice T n ι :=
  fun _ hA => T.matrix_card_le _ hA

omit [DecidableEq n] [Nonempty n] in
theorem bot_mem_model (ι : Type) [Fintype ι] : ⊥ ∈ model_sublattice T n ι := by
  rw [mem_model_sublattice_iff, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem map_mem_model (t : Matrix κ ι ℤ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    A.map t ∈ model_sublattice T n κ := by
  rw [mem_model_sublattice_iff, derivation_compatibility_of_basis]
  exact T.matrix_mem_1 _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem inf_comap_mem_model (t : Matrix κ ι ℤ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι)
    (B : (T.toint_102.exists_joint_modular_model n).Sub κ) (hB : B ∈ model_sublattice T n κ) : A ⊓ B.exi_108 t ∈ model_sublattice T n ι := by
  rw [mem_model_sublattice_iff, OrderIso.map_inf, flat_map_tensor_identity]
  exact T.subspace_correspondence_inf_matrix _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem direct_sum_mem_model (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι)
    (B : (T.toint_102.exists_joint_modular_model n).Sub κ)
    (hB : B ∈ model_sublattice T n κ) : A.sum_index_submodule B ∈ model_sublattice T n (ι ⊕ κ) := by
  rw [mem_model_sublattice_iff, flat_submodule_sum_prod_reindex]
  exact Closed_1.mem_complexity_select T _ (T.matrix_mem_closed _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem translate_mem_model (t : ℝ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    translate_subspace T n t A ∈ model_sublattice T n ι := by
  rw [mem_model_sublattice_iff, flat_translate]
  exact T.iterate_mem_ratio_closure t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem translate_eq_scale_order_iso (t : ℝ) (A : coordinate_sublattice T.toCommensurableSublatticeFamily n ι) :
    translate_subspace T n t A.1 = (scale_order_iso T.toCommensurableSublatticeFamily n (-t) ι A).1 := flat.injective <| by
  rw [flat_translate, flat_shift]
  exact T.matrix_family_identity t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem translate_le_self (t : ℝ) (ht : 0 ≤ t) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    translate_subspace T n t A ≤ A := by
  rw [← flat.le_iff_le, flat_translate]
  exact T.ackermann_iterate_bound t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem translate_sup_shift_eq (t φ : ℝ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    translate_subspace T n t A ⊔ translate_subspace T n φ ((lift_subobject n T.o).pow ι) =
      translate_subspace T n t (A ⊔ translate_subspace T n (φ - t) ((lift_subobject n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flat_translate, flat_translate_lift_pow, flat_translate, OrderIso.map_sup,
      flat_translate_lift_pow]
  exact T.shift_sup_initial t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem sup_translate_mem_coordinate_sublattice (φ : ℝ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    A ⊔ translate_subspace T n φ ((lift_subobject n T.o).pow ι) ∈ coordinate_sublattice T.toCommensurableSublatticeFamily n ι := by
  rw [mem_coordinate_sublattice_iff_2, OrderIso.map_sup, flat_translate_lift_pow]
  exact T.matrix_mem φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem distance_eq_sup_truncations (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι)
    (B : (T.toint_102.exists_joint_modular_model n).Sub ι)
    (hB : B ∈ model_sublattice T n ι) : subspace_distance T.toCompleteStrictRank n A B = ⨆ φ : ℕ, subspace_distance T.toCompleteStrictRank n
      (A ⊔ B ⊔ translate_subspace T n φ ((lift_subobject n T.o).pow ι))
          (B ⊔ translate_subspace T n φ ((lift_subobject n T.o).pow ι)) := by
  simp only [subspace_distance, OrderIso.map_sup, flat_translate_lift_pow]
  rw [← ENNReal.iSup_div, T.relative_measure_eq_of_le _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem exists_model_of_compatible_truncations (A : ℕ → (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : ∀ k, A k ∈ coordinate_sublattice T.toCommensurableSublatticeFamily n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ translate_subspace T n k ((lift_subobject n T.o).pow ι)) :
    ∃ B ∈ model_sublattice T n ι, ∀ k : ℕ, B ⊔ translate_subspace T n k ((lift_subobject n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flat_translate_lift_pow]
  refine ⟨flat.symm B, by rw [mem_model_sublattice_iff, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flat_translate_lift_pow]
  exact hk k

omit [DecidableEq n] in
theorem truncated_distance_bound (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ coordinate_sublattice T.toCommensurableSublatticeFamily n ι) :
    Tendsto (fun φ : ℝ => subspace_distance T.toCompleteStrictRank n A (translate_subspace T n (-φ) ((lift_subobject n T.o).pow ι)) +
      subspace_distance T.toCompleteStrictRank n (translate_subspace T n φ ((lift_subobject n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [subspace_distance, flat_translate_lift_pow, ← ENNReal.add_div]
  exact (tendsto_div_card_zero_iff (n := n)).2 (T.tails _ hA)

def Closed_1.exists_joint_modular_model : Closed_1 where
  toCommensurableSublatticeFamily := CommensurableSublatticeFamily.exists_joint_modular_model T.toCommensurableSublatticeFamily n
  C := model_sublattice T n
  matrix_card_le := coordinate_sublattice_le_model T n
  bot_mem' := bot_mem_model T n
  matrix_mem_1 := fun {_ _} [_] [_] t A hA => map_mem_model T n t A hA
  subspace_correspondence_inf_matrix := fun {_ _} [_] [_] t A hA B hB => inf_comap_mem_model T n t A hA B hB
  matrix_mem_closed := fun {_ _} [_] [_] A hA B hB => direct_sum_mem_model T n A hA B hB
  exists_uniform_valuation_bound_of_is_algebraic := translate_subspace T n
  iterate_mem_ratio_closure := fun t {_} [_] A hA => translate_mem_model T n t A hA
  matrix_family_identity := fun t {_} [_] A => translate_eq_scale_order_iso T n t A
  ackermann_iterate_bound := fun t ht {_} [_] A hA => translate_le_self T n t ht A hA
  shift_sup_initial := fun t φ {_} [_] A hA => translate_sup_shift_eq T n t φ A hA
  matrix_mem := fun φ {_} [_] A hA => sup_translate_mem_coordinate_sublattice T n φ A hA
  relative_measure_eq_of_le := fun {_} [_] A hA B hB => distance_eq_sup_truncations T n A hA B hB
  limit := fun {_} [_] A hA h => exists_model_of_compatible_truncations T n A hA h
  tails := fun {_} [_] A hA => truncated_distance_bound T n A hA

def Closed_1.model_subobject_reindexing : SubobjectReindexing T (Closed_1.exists_joint_modular_model T n) n where
  e _ _ := flat
  map t S := by rw [matrix_tensor_identity_eq_tensor_identity]; exact derivation_compatibility_of_basis t S
  comap t S := by rw [matrix_tensor_identity_eq_tensor_identity]; exact flat_map_tensor_identity t S
  rel S S' := card_mul_div_card _
  o ι _ := flat_lift_pow ι
  mem _ := Iff.rfl
  exists_uniform_valuation_bound_of_is_algebraic t _ _ S := flat_translate T n t S
end Closed

theorem finite_matrix_theorem : exists_subobject_reindexing_1 := fun T n _ _ _ => ⟨Closed_1.exists_joint_modular_model T n, ⟨Closed_1.model_subobject_reindexing T n⟩⟩

end w_arith.AllDegreesForm_1

end

end

section

open Ari_102
open scoped ENNReal

namespace w_arith.AllDegreesForm_1

private theorem select_option_prod_map {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrix_tensor_identity n (complexity_select_option ℤ f) = complexity_select_option ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [matrix_tensor_identity, complexity_select_option, Prod.ext_iff, hj, hi, eq_comm]

private theorem inf_projection_preimages {M : int_102 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.exi_108 (matrix_tensor_identity n (complexity_select_option ℤ Sum.inl)) ⊓ Y.exi_108 (matrix_tensor_identity n (complexity_select_option ℤ Sum.inr)) =
      (X.sum_index_submodule Y).map (complexity_select_option ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [select_option_prod_map, select_option_prod_map]
  ext y
  simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_map_reindex_iff,
      int_102.Sub.mem_sum_index_submodule_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : Closed_1} {n : Type} [Fintype n] [DecidableEq n] (h : SubobjectReindexing T T' n)
  (a : T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index))

private def prime_subspace_transform (g : configuration_permutation_subgroup prime_measure_index) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem equiv_action_apply (g : configuration_permutation_subgroup prime_measure_index) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (prime_subspace_transform h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem extension_sum_index_submodule {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.sum_index_submodule B) = ((h.e ι S).sum_index_submodule (h.e κ B)).map
        (complexity_select_option ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, OrderIso.map_inf, h.comap, h.comap, inf_projection_preimages]

end Power

theorem finite_submodule_theorem : prime_local_field_condition := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := prime_subspace_transform h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, subspace_correspondence_inf_matrix := ?_,
    sum_index_submodule := ?_, exists_uniform_valuation_bound_of_is_algebraic := ?_ }, fun g ι _ S => equiv_action_apply h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [equiv_action_apply]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [equiv_action_apply, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_action_apply]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (prime_subspace_transform h a g S) (prime_subspace_transform h a g S')
    rw [equiv_action_apply, equiv_action_apply, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [equiv_action_apply, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [equiv_action_apply, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [equiv_action_apply, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [equiv_action_apply, OrderIso.map_inf, h.comap]
    exact a.subspace_correspondence_inf_matrix g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [equiv_action_apply, extension_sum_index_submodule]
    rw [a.map g _ _ (T.matrix_mem_closed _ (hC hS) _ (hC hB)), a.sum_index_submodule g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_action_apply, h.exists_uniform_valuation_bound_of_is_algebraic]
    exact a.exists_uniform_valuation_bound_of_is_algebraic g t _ (hC hS)

end w_arith.AllDegreesForm_1

end

namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

section
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem local_matrix_error_eq_zero (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (projection_intertwines_matrix : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.local_matrix_error p (integral_multiplication_matrix ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := local_matrix_error_add_bound E S p hx hy0
  rw [← hy, finite_rank_valuation_bound E S p hm, padicValInt.eq_zero_of_not_dvd projection_intertwines_matrix] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem local_matrix_error_pow (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.local_matrix_error p (integral_multiplication_matrix ω ι (x ^ k)) (E.st.e ι S) =
        k * A.local_matrix_error p (integral_multiplication_matrix ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := finite_rank_valuation_bound E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, local_matrix_error_add_bound E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem prime_distribution_condition_holds_1 : prime_distribution_condition_11 := by
  intro char differential_membership_iff A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.local_matrix_error ℓ (integral_multiplication_matrix ω ι a) (E.st.e ι S) = _
  have hw : A.GeneratedSublattice (E.st.e ι S) := (differential_membership_iff A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have h_lt_973 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, h_le_3233, hβ⟩ := exists_prime_power_decomposition (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have h_ne_zero_1056 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := local_matrix_error_eq_zero E S ℓ h_ne_zero_1056 hm h_le_3233 hβ
  have h_loc_2612 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h_loc_21744 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.local_matrix_error p (integral_multiplication_matrix ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine local_matrix_error_eq_zero E S p hα0 h_loc_2612 ?_ h_loc_21744
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have h_loc_11398 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := h_loc_21744
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have h_loc_20015 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 h_loc_11398
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h_loc_20015
  have h_loc_731 : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have h_loc_11354 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have h_loc_15409 : log_residue_norm α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [log_residue_norm, derivation_finset_prod, h_loc_11354, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := log_residue_norm_formula E S char hw hα0
  rw [DenseRationalPlaceSystem.local_component_lifting, tsum_eq_single ℓ (fun p
      hp => by rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real, tα p hp, ENNReal.toReal_zero, mul_zero]),
    DenseRationalPlaceSystem.matrix_weight_eq_to_real, h_loc_15409] at hτ
  have hα' : (A.local_matrix_error ℓ (integral_multiplication_matrix ω ι α) (E.st.e ι S)).toReal = j * Fin_101.eta_100 S := by
    field_simp at hτ
    nlinarith [hτ]
  have ten_101 := local_matrix_error_pow E S ℓ ha h
  rw [hab, local_matrix_error_add_bound E S ℓ hα0 h_ne_zero_1056, tβ, add_zero] at ten_101
  have h_loc_17422 : (h : ℝ) * (A.local_matrix_error ℓ (integral_multiplication_matrix ω ι a) (E.st.e ι S)).toReal = j * Fin_101.eta_100 S := by
    rw [← hα', ten_101, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h_loc_5238 : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact h_le_3233 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have h_ne_zero_53 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have wed_100 : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 h_ne_zero_1056), h_loc_731,
      padicValInt.eq_zero_of_not_dvd h_loc_5238, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.local_matrix_error ℓ (integral_multiplication_matrix ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * Fin_101.eta_100 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast wed_100
    apply mul_left_cancel₀ hh'.ne'
    rw [h_loc_17422, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (local_matrix_error_ne_top_1 E S hw ℓ a)]

end w_arith.AllDegreesForm_1
