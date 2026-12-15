import P.LocalLogBounds_M67108
import P.PrimeCongruenceOfMatrixSumBound_M39455
import P.AdmissibleExponentRuleBound_M72925
import P.MapWeightedResidueZero_M36813
import P.OneLeLogNormDiscrSum_M11847
import P.NormalizedErrorBound_M17207

noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 E
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem list_sum_le_add_length_mul {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem le_sum_of_mem_1 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (le_sum_of_mem_1 l x hx).trans (Nat.le_add_left _ _)

private theorem list_sum_map_mono {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (list_sum_map_mono c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem sum_map_flat_map_le {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sum_map_flat_map_le g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem list_sum_map_mul {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def etale_lattice_pairs (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ) (s : RationalUltrascale) : List (BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)) := T.rules.flatMap fun r =>
  PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) :: (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false f.P, PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : FiniteVariableData} {field_tower_polynomial_criterion : T.V → ℝ} {s : RationalUltrascale} {m : ℕ}

theorem tower_affine_relation_system (h : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hl : ∀ r ∈ T.rules, 0 ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k) {r : WeightedFiniteSupport T.ι T.V}
    (hr : r ∈ T.rules) : (SevenIndexConstraint.t r.z r.T (field_tower_polynomial_criterion r.z) : SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k :=
  ⟨(show (SevenIndexConstraint.t r.z r.T r.θ : SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem matrix_list_sum_le (h : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hl : ∀ r ∈ T.rules, 0 ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k) :
    (∀ x ∈ etale_lattice_pairs T field_tower_polynomial_criterion s, x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m) ∧ matrix_list_prod_bound x ≤ 35 * m ^ 3) ∧
    ((etale_lattice_pairs T field_tower_polynomial_criterion s).map matrix_list_prod_bound).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ∈ etale_lattice_pairs T field_tower_polynomial_criterion s ∧
      (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false (r.K T.o)) ∈ etale_lattice_pairs T field_tower_polynomial_criterion s ∧
      ∀ f ∈ r.pl, (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false f.P) ∈ etale_lattice_pairs T field_tower_polynomial_criterion s ∧
        (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ etale_lattice_pairs T field_tower_polynomial_criterion s := by
  have hk : T.k ≤ m := h.k
  have h_mem_2054 : ∀ r ∈ T.rules, (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)).box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m) := fun r hr =>
    (ExplicitBounds_1.determinant_system_condition.residue_lattice_approximation_condition_holds T s m (scale_parameters_admissible h) r.z r.T _ (tower_affine_relation_system h hl hr)).mono fun _ ha => ha.1
  have h_mem_790 : ∀ r ∈ T.rules, (PrimeListAlgorithms.up T s false (r.K T.o)).box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m) := fun r hr =>
    (ExplicitBounds_1.determinant_system_condition.residue_frame_extension_condition_holds T s m (scale_parameters_admissible h) _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have h_mem_996 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (PrimeListAlgorithms.up T s false f.P).box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m) := fun r hr f hf =>
    (ExplicitBounds_1.determinant_system_condition.residue_frame_extension_condition_holds T s m (scale_parameters_admissible h) _ ((ExplicitBounds_1.determinant_system_condition.rule_product_bound_eq_sum_and_constraints T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h_mem_1546 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (PrimeListAlgorithms.up T s true (.atom (.t r.z {f.ϖ} r.θ))).box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m) := fun r hr f hf =>
    (ExplicitBounds_1.determinant_system_condition.residue_lattice_approximation_condition_holds T s m (scale_parameters_admissible h) r.z {f.ϖ} r.θ ((ExplicitBounds_1.determinant_system_condition.prime_residue_principle_1 T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have szp_100 : ∀ x ∈ etale_lattice_pairs T field_tower_polynomial_criterion s, x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h_mem_2054 r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_2054 r hr, h_mem_790 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_2054 r hr, h_mem_996 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_2054 r hr, h_mem_1546 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have height_linear_forms_le : ∀ (b : Bool) x, matrix_list_prod_bound (PrimeListAlgorithms.up T s b x) ≤ c * matrix_list_prod_bound x := fun b x => ExplicitBounds_1.determinant_system_condition.prime_residue_frame_condition_holds T s m (scale_parameters_admissible h) b x
  have h_loc_17530 : ∀ r ∈ T.rules,
      ((PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) :: (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false f.P, PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          matrix_list_prod_bound).sum ≤ c * (3 * matrix_list_prod_bound (r.K T.o)) := by
    intro r hr
    have hS1 : matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) ≤ c := by simpa [exists_common_source_indices, matrix_list_prod_bound] using height_linear_forms_le true (exists_common_source_indices field_tower_polynomial_criterion r)
    have hK := height_linear_forms_le false (r.K T.o)
    have mat_106 : ((r.pl.flatMap fun f =>
        [PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false f.P, PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          matrix_list_prod_bound).sum ≤ (r.pl.map fun f => c * (matrix_list_prod_bound f.P + 1 + 1 + 1)).sum := by
      refine sum_map_flat_map_le _ _ _ r.pl fun f _ => ?_
      have h1 := height_linear_forms_le false f.P
      have h2 : matrix_list_prod_bound (PrimeListAlgorithms.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [matrix_list_prod_bound] using height_linear_forms_le true (.atom (.t r.z {f.ϖ} r.θ))
      show matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) + matrix_list_prod_bound (PrimeListAlgorithms.up T s false f.P) +
        (matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) + matrix_list_prod_bound (PrimeListAlgorithms.up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have log_height_le_of_size_bound := (ExplicitBounds_1.determinant_system_condition.rule_product_bound_eq_sum_and_constraints T h.wf r hr).1
    have htwo : (r.pl.map fun f => matrix_list_prod_bound f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (matrix_list_prod_bound f.P + 1)).sum :=
      list_sum_map_mono _ _ r.pl fun f _ => by
        have := Ari_102.Pri_101.prime_power_bound_condition.one_le_list_prod_bound f.P
        omega
    rw [List.sum_map_mul_left] at mat_106 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * matrix_list_prod_bound (r.K T.o) = c + c * (r.pl.map fun f => matrix_list_prod_bound f.P + 1).sum := by rw [log_height_le_of_size_bound]; ring
    have e0 : matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false (r.K T.o)) =
        matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) + matrix_list_prod_bound (PrimeListAlgorithms.up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h_le_3987 : ((etale_lattice_pairs T field_tower_polynomial_criterion s).map matrix_list_prod_bound).sum ≤ 35 * m ^ 3 := by
    have h1 := sum_map_flat_map_le _ matrix_list_prod_bound (fun r => c * (3 * matrix_list_prod_bound (r.K T.o))) T.rules h_loc_17530
    have h2 : (T.rules.map fun r => c * (3 * matrix_list_prod_bound (r.K T.o))).sum = c * 3 * (T.rules.map fun r => matrix_list_prod_bound (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((etale_lattice_pairs T field_tower_polynomial_criterion s).map matrix_list_prod_bound).sum ≤ c * 3 * (T.rules.map fun r => matrix_list_prod_bound (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨szp_100 x hx, (le_sum_of_mem_1 _ _ (List.mem_map_of_mem hx)).trans h_le_3987⟩, h_le_3987, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) :: (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s false f.P, PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r) ⊓ PrimeListAlgorithms.up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ etale_lattice_pairs T field_tower_polynomial_criterion s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : PrimeListAlgorithms.ValuedLatticeRealization T s m dp w ε)

theorem cubic_splitting_estimate (hH : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules)
    {f : Pad_200 T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.reindex_sigma_of_admissible r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (Con_101.rel S (L.ev T false f.P) +
      Con_101.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aeval_mem_span_of_quotient_span := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, h_arg_10815⟩ := ExplicitBounds_1.determinant_system_condition.rule_product_bound_eq_sum_and_constraints T hH.wf r hr
  obtain ⟨h_loc_8850, h_arg_4129⟩ := h_arg_10815 f hf
  have h_le_5327 : matrix_list_prod_bound f.P ≤ T.k := ((ExplicitBounds_1.determinant_system_condition.prime_residue_principle_1 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have h_loc_9764 := ExplicitBounds_1.determinant_system_condition.residue_frame_extension_condition_holds T s m (scale_parameters_admissible hH) f.P h_loc_8850
  have h_loc_17483 := ExplicitBounds_1.determinant_system_condition.residue_frame_extension_condition_holds T s m (scale_parameters_admissible hH) (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨h_arg_4129, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have log_height_le_of_size_bound : matrix_list_prod_bound (PrimeListAlgorithms.up T s false f.P) + matrix_list_prod_bound (PrimeListAlgorithms.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := ExplicitBounds_1.determinant_system_condition.prime_residue_frame_condition_holds T s m (scale_parameters_admissible hH) false f.P
    have h2 := ExplicitBounds_1.determinant_system_condition.prime_residue_frame_condition_holds T s m (scale_parameters_admissible hH) false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : matrix_list_prod_bound (BoundedLatticePairs.atom (SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ)) : BoundedLatticePairs (SevenIndexConstraint T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * matrix_list_prod_bound f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (h_le_5327.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * matrix_list_prod_bound f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.reindexed_sum_triangle r hr f hf S (P ⊓ O) K
  have e2 := L.reindexed_sum_le_depth_mul_rel r hr f hf (P ⊓ O) K
  have h_le_263 : P ⊓ O ≤ K := (ExplicitBounds_1.determinant_system_condition.eval_atom_le_bound T s L.val r).2 f hf
  rw [show Con_101.rel (P ⊓ O) K = 0 by simp [Con_101.rel, inf_eq_left.mpr h_le_263], mul_zero] at e2
  have spe_100 := L.inf_le_add r hr f hf (PrimeListAlgorithms.up T s false f.P) (PrimeListAlgorithms.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have finite_prime_condition_of_max_valuation_diff := L.reindexed_sum_triangle r hr f hf S aeval_mem_span_of_quotient_span O
  have integral_polynomial_hypothesis_of_aux_conditions := L.reindexed_sum_le_depth_mul_rel r hr f hf S P
  have eval_zero_combination_eq_sq := L.reindexed_sum_le_depth_mul_rel r hr f hf S aeval_mem_span_of_quotient_span
  have h_loc_14860 : L.reindex_sigma_of_admissible r f aeval_mem_span_of_quotient_span O ≤ 7 * w * ε :=
    (determinant_superadditive_observable L).reindex_lattice_pair_atom (scale_parameters_admissible hH) hε hw r hr f hf
  have differential_control_of_integrality : L.io P O ≤ 3 * w * ε := (determinant_superadditive_observable L).bounded_frame_approximation_principle hε none _ _ h_loc_9764 h_loc_17483 log_height_le_of_size_bound
  change L.reindex_sigma_of_admissible r f S (P ⊓ O) ≤ L.reindex_sigma_of_admissible r f S P + L.reindex_sigma_of_admissible r f S O + L.io P O at spe_100
  change L.io P O ≤ 3 * w * ε at differential_control_of_integrality
  change L.reindex_sigma_of_admissible r f S K ≤ c * (Con_101.rel S P + Con_101.rel S aeval_mem_span_of_quotient_span) + 10 * w * ε
  rw [mul_add]
  linarith

theorem uniform_complexity_add_bound (hH : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hl : ∀ r ∈ T.rules, 0 ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false f.P) +
        Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, h_le_2489, -, -, hlen, -⟩ := ExplicitBounds_1.determinant_system_condition.prime_residue_principle_1 T hH.wf T.k le_rfl r hr
  have hN := s.period_index_pos
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.index_mem
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have h_le_2578 : 1 ≤ m := by exact_mod_cast hm1
  have global_bound_of_local_estimates_1 := hH.k
  have h_loc_10259 : (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)).box_parametrization_principle (fun a => PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m a ∧ PrimeListAlgorithms.EtaleSolution.solution_matches_option T (some r.z) a) :=
    ExplicitBounds_1.determinant_system_condition.residue_lattice_approximation_condition_holds T s m (scale_parameters_admissible hH) r.z r.T _ (tower_affine_relation_system hH hl hr)
  have h_loc_19076 : (PrimeListAlgorithms.up T s false (r.K T.o)).box_parametrization_principle (fun a => PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m a ∧ PrimeListAlgorithms.EtaleSolution.solution_matches_option T none a) :=
    ExplicitBounds_1.determinant_system_condition.residue_frame_extension_condition_holds T s m (scale_parameters_admissible hH) (r.K T.o) (hH.wf.rule r hr).2.1
  have h_le_6557 : matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) ≤ 7 * m ^ 2 := by
    have h1 : matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) ≤ 7 * m ^ 2 * matrix_list_prod_bound (exists_common_source_indices field_tower_polynomial_criterion r) :=
      ExplicitBounds_1.determinant_system_condition.prime_residue_frame_condition_holds T s m (scale_parameters_admissible hH) true (exists_common_source_indices field_tower_polynomial_criterion r)
    simpa [exists_common_source_indices, matrix_list_prod_bound] using h1
  have h_le_2107 : matrix_list_prod_bound (PrimeListAlgorithms.up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := ExplicitBounds_1.determinant_system_condition.prime_residue_frame_condition_holds T s m (scale_parameters_admissible hH) false (r.K T.o)
    have h2 : matrix_list_prod_bound (r.K T.o) ≤ m := h_le_2489.trans global_bound_of_local_estimates_1
    calc matrix_list_prod_bound (PrimeListAlgorithms.up T s false (r.K T.o)) ≤ 7 * m ^ 2 * matrix_list_prod_bound (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have h_le_6046 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h_le_2578 (by norm_num)
  have log_height_le_of_size_bound : matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) + matrix_list_prod_bound (PrimeListAlgorithms.up T s false (r.K T.o)) ≤ w := by omega
  have h_loc_11894 : ((PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)).eval L.val ⊔ (PrimeListAlgorithms.up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.RationalUltrascale.mat_100 T.dep s r.ω r.γ) ≤ (PrimeListAlgorithms.up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.RationalUltrascale.M T.dep s : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)).eval L.val ⊓ L.val (G.RationalUltrascale.mat_100 T.dep s r.ω r.γ)) ⊔
        (G.RationalUltrascale.Pol_101 T.dep s : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)).eval L.val ≤ (PrimeListAlgorithms.up T s false (r.K T.o)).eval L.val :=
      (ExplicitBounds_1.determinant_system_condition.eval_atom_le_bound T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (ExplicitBounds_1.determinant_system_condition.eval_up_le T s L.val true (exists_common_source_indices field_tower_polynomial_criterion r)) (ExplicitBounds_1.determinant_system_condition.eval_up_le T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have h_loc_19072 : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.reindex_sigma_of_admissible r f (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.bound_le_norm_mul_pow r hr _ _ (h_loc_10259.mono fun _ h => h.1) (h_loc_19076.mono fun _ h => h.1) (h_loc_10259.mono fun _ h => h.2)
      (h_loc_19076.mono fun _ h => h.2) log_height_le_of_size_bound
      (fun β => (ExplicitBounds_1.determinant_system_condition.eval_up_le T s L.val true (exists_common_source_indices field_tower_polynomial_criterion r)).trans (ExplicitBounds_1.determinant_system_condition.lattice_eval_le_generator T s L.val β)) h_loc_11894
  have hTS : -((3 * (matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) :=
    (determinant_superadditive_observable L).slope_eval_lower_bound (some r.z) _ h_loc_10259 ((Nat.le_add_right _ _).trans log_height_le_of_size_bound)
  have hTK : -((3 * (matrix_list_prod_bound (PrimeListAlgorithms.up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    (determinant_superadditive_observable L).slope_eval_lower_bound none _ h_loc_19076 ((Nat.le_add_left _ _).trans log_height_le_of_size_bound)
  have h_loc_5590 : (matrix_list_prod_bound (PrimeListAlgorithms.up T s true (exists_common_source_indices field_tower_polynomial_criterion r)) : ℝ) + matrix_list_prod_bound (PrimeListAlgorithms.up T s false (r.K T.o)) ≤ w := by exact_mod_cast log_height_le_of_size_bound
  have h_le_7000 : -L.Ψ (some r.z) (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right h_loc_5590 hε
    nlinarith
  have h_loc_7789 : (r.pl.map fun f => L.reindex_sigma_of_admissible r f (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false f.P) +
        Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := list_sum_le_add_length_mul r.pl (fun f => L.reindex_sigma_of_admissible r f (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false f.P) +
        Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := cubic_splitting_estimate L hH hε hw hr hf (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r))
        linarith
    rwa [list_sum_map_mul] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact list_sum_map_mul _ _ _
  rw [hC] at h_loc_19072
  have h_loc_16517 : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans global_bound_of_local_estimates_1
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h_loc_1531 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right h_loc_16517 hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have height_ratio_le : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, height_ratio_le]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem residue_weight_estimate {𝒲 : List (BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, matrix_list_prod_bound x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ)
    (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_loc_9872 : L.local_prime_weight_3 T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : BoundedLatticePairs (SevenIndexConstraint T.ι T.V)) (h₁ : PrimeListAlgorithms.up T s b u ∈ 𝒲) (h₂ : (PrimeListAlgorithms.up T s b u ⊓ PrimeListAlgorithms.up T s b' u') ∈ 𝒲) :
    |Con_101.rel (L.ev T b u) (L.ev T b' u') - Con_101.rel (G.residue_weighted_subobject s ζ E σ y' u) (G.residue_weighted_subobject s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have log_height_le_of_size_bound : ∀ x ∈ 𝒲, (matrix_list_prod_bound x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (h_loc_9872 _ h₁) (log_height_le_of_size_bound _ h₁)
  have e₂ := le_trans (h_loc_9872 _ h₂) (log_height_le_of_size_bound _ h₂)
  rw [ExplicitBounds_1.determinant_system_condition.residue_coordinate_lift T s p W ζ σ E y' hy b u, ExplicitBounds_1.determinant_system_condition.residue_coordinate_lift T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (ExplicitBounds_1.lattice_valuation_difference_bound (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem prime_rule_weight_bound {Q : ℕ} {J : ℝ} (hH : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hl : ∀ r ∈ T.rules, 0 ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k)
    (h_loc_16021 : 0 ≤ J) (hF : lattice_pair_list_condition T s m Q J (etale_lattice_pairs T field_tower_polynomial_criterion s)) : ultrascale_parameter_bound T field_tower_polynomial_criterion s m Q J := by
  have hT := hH.wf
  intro M hM h_loc_9014
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, h_loc_14388⟩ := hF M hM h_loc_9014
  have h_loc_7132 : 0 < J := ExplicitBounds_1.pos_of_prime_le_pow hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_loc_14388 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, h_loc_10644⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, fun y' hy' => ?_⟩
  have h0 := ExplicitBounds_1.determinant_system_condition.weighted_congruence_component_compatibility T _ J q y e p y' hT hV hy'
  obtain ⟨szp_100, -, hmem⟩ := matrix_list_sum_le hH hl
  have key := residue_weight_estimate L (by positivity) (fun x hx => (szp_100 x hx).2) ζ σ E y' h0 (h_loc_10644 y' hy')
  have factorial_smul_divided_power := ExplicitBounds_1.determinant_system_condition.admissible_exponent_rule_bound T _ J q y e hT h_loc_7132 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_loc_17530 := uniform_complexity_add_bound L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := ExplicitBounds_1.determinant_system_condition.prime_residue_principle_1 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_loc_21736 := factorial_smul_divided_power r hr f hf
    have h2' := mat_106 f hf
    refine ⟨mul_nonneg h_loc_21736.1 h2'.1, ?_⟩
    have := mul_le_mul h_loc_21736.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨analytic_geometry, hC⟩ := ExplicitBounds_1.list_sum_bounds r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := ExplicitBounds_1.list_sum_gap_bound r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false f.P))
    (fun f => Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' (exists_common_source_indices field_tower_polynomial_criterion r)) (G.residue_weighted_subobject s ζ E σ y' f.P))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' (exists_common_source_indices field_tower_polynomial_criterion r)) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (Con_101.rel (L.ev T true (exists_common_source_indices field_tower_polynomial_criterion r)) (L.ev T false (r.K T.o)))
    (Con_101.rel (G.residue_weighted_subobject s ζ E σ y' (exists_common_source_indices field_tower_polynomial_criterion r)) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) h_loc_17530
  have he := ExplicitBounds_1.determinant_system_condition.normalized_error_bound T.k m _ r.γ s.N hk hH.k hH.index_mem analytic_geometry hC h_ne_zero_669 h_loc_9386
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem backward_orbit_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {S : ExplicitBounds_1.PrimeCutoffData d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : ExplicitBounds_1.RationalUltrascale.PrimeCutoffBounds_1 S b C J t (100 * m ^ 3)) (hH : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hl : ∀ r ∈ T.rules, 0 ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k)
    (h_loc_16021 : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : ultrascale_parameter_bound T field_tower_polynomial_criterion s m Q J :=
  have ok := matrix_list_sum_le hH hl
  prime_rule_weight_bound hH hl h_loc_16021 (backward_orbit_bound_of_splitting pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end w_arith.PrimeSumEstimates
