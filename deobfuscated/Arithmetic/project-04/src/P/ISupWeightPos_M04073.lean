import P.ExistsResidueSpecialization_M80446
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open NumberField Height Module E291425 ENNReal
noncomputable section

section
variable {ι ι' B κ : Type} [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ]
def embedding_family_bound (j : B → base_field) (u : B → κ → base_field) (c : ℝ) : Prop := ∃ (K : translated_modular_norm) (j' : B → K.F) (u' : B → κ → K.F),
  (∀ β, j β = j' β) ∧ (∀ β i, u β i = u' β i) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
    ∀ a b, pointwise_sum_mem (fun w => Real.log (isi_100 w)) j' u' a b ≤ c * finrank ℚ K.F
theorem unit_log_bound : embedding_family_bound (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨translated_modular_norm.gen fun _ : Unit => 1, fun _ => 1, fun _ _ => 1, fun _ => rfl, fun _ _ => rfl,
  fun _ => ⟨one_ne_zero, fun _ => one_ne_zero⟩, fun a b => by simp [pointwise_sum_mem]⟩
theorem iSup_weight_pos {F : Type} [Field F] (w : F → ℝ) (hw : ∀ x, x ≠ 0 → 0 < w x) {a : ι → F} (ha : a ≠ 0) :
    0 < ⨆ i, w (a i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  exact (hw _ hi).trans_le (le_ciSup (f := fun i => w (a i)) (Finite.bddAbove_range _) i)
theorem finite_place_nat_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N : ℕ) : w N ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (w.add_le _ _).trans (max_le ih (map_one w).le)
theorem eventually_finite_place_eq_one_3 {F : Type} [Field F] [NumberField F] (j : B → F) (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) :
    ∀ᶠ w : FinitePlace F in Filter.cofinite, ∀ β, w (j β) = 1 ∧ ∀ i, w (u β i) = 1 :=
  Filter.eventually_all.2 fun β => (Filter.eventually_cofinite.2 (finite_valuation_ne_one_1 (h0 β).1)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_cofinite.2 (finite_valuation_ne_one_1 ((h0 β).2 i)))
theorem ranked_value_uniform_bound {F : Type} [Field F] [NumberField F] {a : ι → F} {b : ι' → F} (ha : a ≠ 0) (hb : b ≠ 0) (j : B → F)
    (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) (c : ℝ) (hc : ∀ a b, pointwise_sum_mem ranked_value_space_of_polynomial_relations j u a b ≤ c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace F, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ w : FinitePlace F, ∃ β, w N * ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) (W W' : Finset (FinitePlace F))
    (hW : ∀ w ∈ W, ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (finite_place_norm w : F) ^ (r + M)) * ⨆ i, w (b i))
    (hW' : ∀ w ∉ W', ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) :
    logHeight a + M * ∑ w ∈ W, ranked_value_space_of_polynomial_relations w ≤ logHeight b + r * c + 2 * finrank ℚ F * Real.log N + r * ∑ w ∈ W', ranked_value_space_of_polynomial_relations w := by
  classical
  have is_compatible_lie_extension : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) ≤ r := r.cast_nonneg
  have key : ∀ w : FinitePlace F, ∃ β, Real.log (⨆ i, w (a i)) + M * (if w ∈ W then ranked_value_space_of_polynomial_relations w else 0) ≤
      Real.log (⨆ i, w (b i)) + r * (Real.log (w (j β)) - if ∃ i, w (u β i) ≠ 1 then ranked_value_space_of_polynomial_relations w else 0) - Real.log (w N) +
        r * (if w ∈ W' then ranked_value_space_of_polynomial_relations w else 0) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := iSup_weight_pos w p ha
    have pb := iSup_weight_pos w p hb
    have analytic_at_of_local_condition := (ranked_value_space_pos w).2.2.le
    have height_one_prime_weight := Real.log_nonpos (p _ is_compatible_lie_extension).le (finite_place_nat_le_one w N)
    have e1 : ∀ β, r * (if ∃ i, w (u β i) ≠ 1 then ranked_value_space_of_polynomial_relations w else 0) ≤ r * ranked_value_space_of_polynomial_relations w := fun β =>
      mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, analytic_at_of_local_condition]) tendsto_inv_pow_at_top_zero
    have e2 : 0 ≤ r * (if w ∈ W' then ranked_value_space_of_polynomial_relations w else 0) := mul_nonneg tendsto_inv_pow_at_top_zero (by split_ifs; exacts [analytic_at_of_local_condition, le_rfl])
    by_cases h1 : w ∈ W
    · obtain ⟨β, h⟩ := hW w h1
      have c0 := p _ (Nat.cast_ne_zero.2 (finite_place_prime_and_dvd_iff w).1.ne_zero)
      have eventually_eq_of_equal_invariants := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_mul, map_pow, map_pow, Real.log_mul (by positivity) pb.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, show Real.log (w (finite_place_norm w : F)) = -ranked_value_space_of_polynomial_relations w from (neg_neg _).symm] at h
      refine ⟨β, ?_⟩
      rw [if_pos h1]; push_cast at h; linarith [e1 β]
    rw [if_neg h1]
    by_cases h2 : w ∈ W'
    · obtain ⟨β, h⟩ := hf w
      have eventually_eq_of_equal_invariants := p _ (h0 β).1
      replace h := Real.log_le_log (mul_pos (p _ is_compatible_lie_extension) pa) h
      rw [map_pow, Real.log_mul (p _ is_compatible_lie_extension).ne' pa.ne', Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_pos h2]; linarith [e1 β]
    · obtain ⟨β, hu, h⟩ := hW' w h2
      have eventually_eq_of_equal_invariants := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_pow, Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_neg fun ⟨i, e⟩ => e (hu i)]; linarith
  choose β hβ using key
  choose α hα using hi
  have infinite_place_nat_cast_5 : ∀ v : InfinitePlace F, v N = N := fun v => by rw [← v.norm_embedding_eq]; simp
  have inf : ∀ v : InfinitePlace F, v.mult * Real.log (⨆ i, v (a i)) ≤ v.mult * Real.log (v N) +
      r * (v.mult * Real.log (v (j (α v)))) + v.mult * Real.log (⨆ i, v (b i)) := fun v => by
    have p : ∀ x, x ≠ 0 → 0 < v x := fun x => InfinitePlace.pos_iff.2
    have pb := iSup_weight_pos v p hb
    have eventually_eq_of_equal_invariants := p _ (h0 (α v)).1
    have h := Real.log_le_log (iSup_weight_pos v p ha) (hα v)
    rw [map_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
    rw [infinite_place_nat_cast_5]; linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v.mult)]
  obtain ⟨fa, complex_linear_part_basis⟩ := log_height_place_expansion ha
  obtain ⟨fb, antilinear_part_eq⟩ := log_height_place_expansion hb
  have fj := Filter.eventually_cofinite.1 (eventually_finite_place_eq_one_3 j u h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union
    (fj.union (finite_valuation_ne_one_1 is_compatible_lie_extension))).union (W.finite_toSet.union W'.finite_toSet)).exists_finset
  have lie_adjoint_matrix := log_product_formula_1 is_compatible_lie_extension
  have period_pairing_sequence := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at complex_linear_part_basis
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at antilinear_part_eq
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, Real.log_one]))))] at lie_adjoint_matrix
  rw [pointwise_sum_mem, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at period_pairing_sequence
  replace period_pairing_sequence : ∑ v : InfinitePlace F, v.mult * Real.log (v (j (α v))) +
    ∑ w ∈ S, (Real.log (w (j (β w))) - if ∃ i, w (u (β w) i) ≠ 1 then ranked_value_space_of_polynomial_relations w else 0) ≤ c := by convert period_pairing_sequence
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun v _ => inf v
  have mul_vec_eq_zero_of_det_ne_zero : ∑ v : InfinitePlace F, v.mult * Real.log (v N) = finrank ℚ F * Real.log N := by
    simp only [infinite_place_nat_cast_5]; rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inl h)),
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inr h))] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at s2
  linarith [mul_le_mul_of_nonneg_left period_pairing_sequence tendsto_inv_pow_at_top_zero]
theorem translated_modular_norm.exists_coordinates_preserving_valuation (K : translated_modular_norm) (O : local_approximation_bound) (a : ι → K.F) : ∃ x : K.F, ⨆ i, K.exists_residue_specialization O (a i) = K.exists_residue_specialization O x ∧
    sup_coordinate_valuation O.1 (fun i => (a i : base_field)) = O.v x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp, by simp [sup_coordinate_valuation]; rfl⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => K.exists_residue_specialization O (a i)
  exact ⟨a i, le_antisymm (ciSup_le hi) (le_ciSup (f := fun i => K.exists_residue_specialization O (a i)) (Finite.bddAbove_range _) i),
    le_antisymm (Finset.sup_le fun j _ => (K.nat_abs_resultant_derivative_le O _ _).1 (hi j))
      (Finset.le_sup (f := fun i => O.v (a i)) (Finset.mem_univ i))⟩
theorem translated_modular_norm.sup_coordinate_valuation_mul_le (K : translated_modular_norm) (O : local_approximation_bound) (a : ι → K.F) (b : ι' → K.F) (x y : K.F) :
    K.exists_residue_specialization O x * ⨆ i, K.exists_residue_specialization O (a i) ≤ K.exists_residue_specialization O y * ⨆ i, K.exists_residue_specialization O (b i) ↔
      O.v x * sup_coordinate_valuation O.1 (fun i => (a i : base_field)) ≤ O.v y * sup_coordinate_valuation O.1 fun i => (b i : base_field) := by
  obtain ⟨a', h1, h2⟩ := K.exists_coordinates_preserving_valuation O a
  obtain ⟨b', h3, h4⟩ := K.exists_coordinates_preserving_valuation O b
  rw [h1, h2, h3, h4, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact K.nat_abs_resultant_derivative_le O _ _
theorem embedding_family_bound.lift {j : B → base_field} {u : B → κ → base_field} {c : ℝ} (hc : embedding_family_bound j u c) (K₁ : translated_modular_norm) :
    ∃ (K : translated_modular_norm) (j' : B → K.F) (u' : B → κ → K.F), K₁.F ≤ K.F ∧ (j = fun β => (j' β : base_field)) ∧
      (u = fun β i => (u' β i : base_field)) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
      ∀ a b, pointwise_sum_mem ranked_value_space_of_polynomial_relations j' u' a b ≤ c * finrank ℚ K.F := by
  obtain ⟨K₀, j', u', hj, hu, h0, h⟩ := hc
  let : Algebra K₀.F (K₀.ana_100 K₁).F :=
    (IntermediateField.inclusion (le_sup_left : K₀.F ≤ (K₀.ana_100 K₁).F)).toRingHom.toAlgebra
  refine ⟨K₀.ana_100 K₁, fun β => algebraMap K₀.F _ (j' β), fun β i => algebraMap K₀.F _ (u' β i), le_sup_right, funext hj,
    funext₂ hu, fun β => ⟨(map_ne_zero _).2 (h0 β).1, fun i => (map_ne_zero _).2 ((h0 β).2 i)⟩, fun a b =>
      (algebra_map_mem_ranked_space j' u' h0 _ h a b).trans_eq ?_⟩
  rw [← finrank_mul_finrank ℚ K₀.F (K₀.ana_100 K₁).F]; push_cast; ring
theorem infinite_place_power_estimate {a : ι → base_field} {b : ι' → base_field} (ha : a ≠ 0) {j : B → base_field} {u : B → κ → base_field} {c : ℝ}
    (hc : embedding_family_bound j u c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace base_field, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ O : local_approximation_bound, ∃ β, O.v N * sup_coordinate_valuation O.1 a ≤ O.v (j β ^ r) * sup_coordinate_valuation O.1 b) :
    ENNReal.ofReal (affineHeight_1 a) + M * continuous_at_gram_of_coordinates {O | ∃ β, sup_coordinate_valuation O.1 a ≤ O.v (j β ^ r * (O.exi_103 : base_field) ^ (r + M)) * sup_coordinate_valuation O.1 b} ≤
      ENNReal.ofReal (affineHeight_1 b + r * c + 2 * Real.log N) +
        r * continuous_at_gram_of_coordinates {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ sup_coordinate_valuation O.1 a ≤ O.v (j β ^ r) * sup_coordinate_valuation O.1 b} := by
  classical
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ : Nonempty (InfinitePlace base_field) := ⟨.mk (IsAlgClosed.lift (R := ℚ) (S := base_field) (M := ℂ)).toRingHom⟩
    obtain ⟨β, h⟩ := hi v
    simpa using (iSup_weight_pos v (fun x => InfinitePlace.pos_iff.2) ha).trans_le h
  obtain ⟨K, j, u, hK, rfl, rfl, h0, hc⟩ := hc.lift ((translated_modular_norm.gen a).ana_100 (translated_modular_norm.gen b))
  obtain ⟨a, rfl⟩ : ∃ a' : ι → K.F, a = fun i => (a' i : base_field) :=
    ⟨fun i => ⟨a i, hK ((le_sup_left : (translated_modular_norm.gen a).F ≤ _) (translated_modular_norm.coordinate_mem_generated_field a i))⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : ι' → K.F, b = fun i => (b' i : base_field) :=
    ⟨fun i => ⟨b i, hK ((le_sup_right : (translated_modular_norm.gen b).F ≤ _) (translated_modular_norm.coordinate_mem_generated_field b i))⟩, rfl⟩
  replace ha : a ≠ 0 := by rintro rfl; exact ha rfl
  replace hb : b ≠ 0 := by rintro rfl; exact hb rfl
  have one : ∀ {τ : Type} [Fintype τ] {x : τ → K.F}, x ≠ 0 → ∀ᶠ w : FinitePlace K.F in Filter.cofinite, ⨆ i, w (x i) = 1 :=
    fun hx => Filter.eventually_cofinite.2 ((log_height_place_expansion hx).1.subset fun w h e =>
      h (Real.eq_one_of_pos_of_log_eq_zero (iSup_weight_pos w (fun x => FinitePlace.pos_iff.2) hx) e))
  have g_of_lefschetz_and_symmetric_operators := Filter.eventually_cofinite.1 ((eventually_finite_place_eq_one_3 j u h0).and ((one ha).and (one hb)))
  have dom : ∀ O (y : K.F), ⨆ i, K.exists_residue_specialization O (a i) ≤ K.exists_residue_specialization O y * ⨆ i, K.exists_residue_specialization O (b i) ↔
      sup_coordinate_valuation O.1 (fun i => (a i : base_field)) ≤ O.v y * sup_coordinate_valuation O.1 fun i => (b i : base_field) := fun O y => by
    simpa using K.sup_coordinate_valuation_mul_le O a b 1 y
  have un : ∀ O (y : K.F), K.exists_residue_specialization O y = 1 ↔ O.v y = 1 := fun O y => by
    simpa [le_antisymm_iff] using and_congr (K.nat_abs_resultant_derivative_le O y 1) (K.nat_abs_resultant_derivative_le O 1 y)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  have exists_definable_point : ∀ W, 0 ≤ K.wt W := fun W => div_nonneg (Finset.sum_nonneg fun w _ => (ranked_value_space_pos w).2.2.le) d0.le
  obtain ⟨W, hW, hlo_145⟩ : ∃ W : Finset (FinitePlace K.F), (∀ w ∈ W, ∃ β,
      ⨆ i, w (a i) ≤ w (j β ^ r * (finite_place_norm w : K.F) ^ (r + M)) * ⨆ i, w (b i)) ∧ M * continuous_at_gram_of_coordinates {O | ∃ β,
        sup_coordinate_valuation O.1 (fun i => (a i : base_field)) ≤ O.v ((j β : base_field) ^ r * (O.exi_103 : base_field) ^ (r + M)) *
          sup_coordinate_valuation O.1 fun i => (b i : base_field)} = M * ENNReal.ofReal (K.wt W) := by
    rcases eq_or_ne M 0 with rfl | hM
    · exact ⟨∅, by simp, by simp⟩
    have : {w : FinitePlace K.F | ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (finite_place_norm w : K.F) ^ (r + M)) * ⨆ i, w (b i)}.Finite :=
      g_of_lefschetz_and_symmetric_operators.subset fun w ⟨β, h⟩ e => by
        rw [e.2.1, e.2.2, map_mul, map_pow, map_pow, (e.1 β).1, one_pow, one_mul, mul_one] at h
        exact (pow_lt_one₀ (apply_nonneg _ _) (((finite_place_prime_and_dvd_iff w).2 _).2 dvd_rfl) (by omega)).not_ge h
    refine ⟨this.toFinset, fun w h => this.mem_toFinset.1 h, ?_⟩
    rw [← measure_specialization_preimage]
    congr 3 with O
    rw [this.mem_toFinset]
    refine exists_congr fun β => ?_
    rw [dom, K.residue_specialization_kernel]; simp
  obtain ⟨β₀, -⟩ := hf (Classical.arbitrary local_approximation_bound)
  have f' : {w : FinitePlace K.F | ¬ ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)}.Finite :=
    g_of_lefschetz_and_symmetric_operators.subset fun w h e => h ⟨β₀, (e.1 _).2, by rw [e.2.1, e.2.2, map_pow, (e.1 _).1, one_pow, one_mul]⟩
  have h_exists_196 : continuous_at_gram_of_coordinates {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ sup_coordinate_valuation O.1 (fun i => (a i : base_field)) ≤ O.v ((j β : base_field) ^ r) *
      sup_coordinate_valuation O.1 fun i => (b i : base_field)} = ENNReal.ofReal (K.wt f'.toFinset) := by
    rw [← measure_specialization_preimage]
    congr 2 with O
    rw [f'.mem_toFinset]
    refine not_congr (exists_congr fun β => and_congr (forall_congr' fun i => (un O _).symm) ?_)
    rw [dom]; simp
  have m := ranked_value_uniform_bound ha hb j u h0 _ hc r M N hN (fun v => by
      obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (K := base_field) v
      simpa using hi v)
    (fun w => by
      obtain ⟨O, rfl⟩ := K.residue_specialization_surjective_2 w
      exact (hf O).imp fun β h => (K.sup_coordinate_valuation_mul_le O a b N (j β ^ r)).2 (by simpa using h))
    W f'.toFinset hW fun w h => not_not.1 fun e => h (f'.mem_toFinset.2 e)
  rw [hlo_145, h_exists_196, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul M.cast_nonneg,
    ← ENNReal.ofReal_mul r.cast_nonneg, ← ENNReal.ofReal_add (affine_height_nonneg_2 _) (mul_nonneg M.cast_nonneg (exists_definable_point _))]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [affine_height_embedding_1, affine_height_embedding_1, translated_modular_norm.wt, translated_modular_norm.wt]
  refine le_of_mul_le_mul_right ?_ d0
  field_simp
  linarith
end

end
end ValuedFieldExtensions_6
