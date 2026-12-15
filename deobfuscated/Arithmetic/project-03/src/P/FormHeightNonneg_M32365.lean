module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem affine_height_eq_log_height_div_degree {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    affineHeight_1 x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight_1, relativeLogHeight_1, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem form_height_eq_log_height {n : ℕ} (l : Fin n → K) :
    formHeight_1 l = Height.logHeight (Fin.cons 1 l : Fin (n + 1) → K) / (Module.finrank ℚ K : ℝ) :=
  affine_height_eq_log_height_div_degree _ fun h => one_ne_zero (congrFun h 0)

private theorem form_height_nonneg_1 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight_1 l := by
  rw [form_height_eq_log_height]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem form_height_singleton (t : K) :
    formHeight_1 ![t] = Height.logHeight₁ t / (Module.finrank ℚ K : ℝ) := by
  have h : (Fin.cons 1 ![t] : Fin 2 → K) = ![1, t] := rfl
  rw [form_height_eq_log_height, h, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight]

private theorem form_height_single_le {m : ℕ} (x : Fin m → K) (i : Fin m) :
    formHeight_1 ![x i] ≤ formHeight_1 x := by
  rw [form_height_eq_log_height, form_height_eq_log_height]
  have h : (Fin.cons 1 ![x i] : Fin 2 → K) =
      (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![0, i.succ] := by
    funext p
    fin_cases p <;> rfl
  rw [h]
  gcongr
  exact Height.logHeight_comp_le _ _

private theorem form_height_le_sum_single {m : ℕ} (t : Fin m → K) : formHeight_1 t ≤ ∑ i, formHeight_1 ![t i] := by
  simp only [form_height_eq_log_height]
  rw [← Finset.sum_div]
  gcongr
  let y : Fin m → Fin 2 → K := fun i => ![1, t i]
  have hy : ∀ i, y i ≠ 0 := fun i h => one_ne_zero (congrFun h 0)
  have key := Height.logHeight_fun_prod_eq hy
  let g : Fin (m + 1) → Fin m → Fin 2 :=
    Fin.cons (fun _ => 0) fun i k => if k = i then 1 else 0
  have hcomp : (Fin.cons 1 t : Fin (m + 1) → K) =
      (fun I : Fin m → Fin 2 => ∏ a, y a (I a)) ∘ g := by
    funext p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [g, y]
    · simp only [Function.comp_apply, g, Fin.cons_succ]
      rw [Finset.prod_eq_single i (fun k _ hk => by simp [y, hk]) (by simp)]
      simp [y]
  have hsum : ∑ i, Height.logHeight (Fin.cons 1 ![t i] : Fin 2 → K) =
      ∑ a, Height.logHeight (y a) := rfl
  rw [hsum, ← key, hcomp]
  exact Height.logHeight_comp_le _ _

private theorem log_abs_number_field_discr_nonneg_1 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem log_finite_place_weight_nonneg (T : Finset (FinitePlace K)) : 0 ≤ Real.log (finite_place_finset_weight T) := by
  unfold finite_place_finset_weight
  rw [← Nat.cast_prod]
  exact Real.log_natCast_nonneg _

theorem multivariate_height_condition_8 (A : ℕ → ℕ → ℕ) : bivariate_bound_spec A := by
  intro hA K _ _ d hd T r a x I j₀ degree_budget hx₀ hunit stable_subspace_of_commuting_span j hj
  obtain ⟨-, eva_108, hsum, hsub⟩ := stable_subspace_of_commuting_span
  have ha₀ : a j₀ ≠ 0 := left_ne_zero_of_mul (eva_108 j₀ degree_budget)
  have coefficient_norm_4 : 0 ≤ Real.log |(discr K : ℝ)| := log_abs_number_field_discr_nonneg_1
  have hL2 : 0 ≤ Real.log (finite_place_finset_weight T) := log_finite_place_weight_nonneg T
  have hS : 0 ≤ ∑ j' ∈ I, formHeight_1 ![a j' / a j₀] :=
    Finset.sum_nonneg fun _ _ => form_height_nonneg_1 _
  have h_ne_zero_861 : (0 : ℝ) ≤ (A (I.card - 1) d : ℝ) := Nat.cast_nonneg _
  by_cases h_loc_15441 : j = j₀
  · subst h_loc_15441
    rw [hx₀, form_height_singleton, Height.logHeight₁_one, zero_div]
    exact mul_nonneg h_ne_zero_861 (by linarith)
  have hjm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨h_loc_15441, hj⟩
  set m := I.card - 1
  have commute_adjoin_of_commute_pow : (I.erase j₀).card = m := Finset.card_erase_of_mem degree_budget
  let e : Fin m ≃ ↥(I.erase j₀) := ((I.erase j₀).equivFinOfCardEq commute_adjoin_of_commute_pow).symm
  have twisted_real_part_cosine_bound : ∀ {M : Type} [AddCommMonoid M] (g : Fin r → M),
      ∑ i, g (e i) = ∑ j ∈ I.erase j₀, g j := fun g => by
    rw [← Finset.sum_coe_sort (I.erase j₀)]
    exact e.sum_comp (fun j => g j)
  let a' : Fin m → K := fun i => -(a (e i) / a j₀)
  let x' : Fin m → K := fun i => x (e i)
  have h_loc_11524 : ∀ i, supported_at_places T (x' i) :=
    fun i => hunit _ (Finset.mem_of_mem_erase (e i).2)
  have h_loc_14086 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
    have h := Finset.add_sum_erase I (fun j => a j * x j) degree_budget
    rw [hsum, hx₀, mul_one] at h
    linear_combination h
  have heq : ∑ i, a' i * x' i = 1 := by
    calc ∑ i, a' i * x' i = ∑ j ∈ I.erase j₀, -(a j / a j₀) * x j :=
          twisted_real_part_cosine_bound fun j => -(a j / a j₀) * x j
      _ = -(∑ j ∈ I.erase j₀, a j * x j) / a j₀ := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [h_loc_14086, neg_neg, div_self ha₀]
  have h_loc_21909 : ∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a' i * x' i ≠ 0 := by
    intro J blo_104
    let f : Fin m ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
    have h_subset_40 : J.map f ⊆ I.erase j₀ := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
      exact (e i).2
    have hne' := hsub _ (h_subset_40.trans_ssubset (Finset.erase_ssubset degree_budget)) (blo_104.map)
    rw [Finset.sum_map] at hne'
    have h : ∑ i ∈ J, a' i * x' i = -(∑ i ∈ J, a (f i) * x (f i)) / a j₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [a', x', f]; simp; ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.2 hne') ha₀
  have hB := hA m d K hd T a' x' h_loc_11524 heq h_loc_21909
  have ha' : formHeight_1 a' ≤ ∑ j' ∈ I, formHeight_1 ![a j' / a j₀] := by
    calc formHeight_1 a' ≤ ∑ i, formHeight_1 ![a' i] := form_height_le_sum_single a'
      _ = ∑ i, formHeight_1 ![a (e i) / a j₀] := Finset.sum_congr rfl fun i _ => by
          simp only [a', form_height_singleton, Height.logHeight₁_neg]
      _ = ∑ j ∈ I.erase j₀, formHeight_1 ![a j / a j₀] := twisted_real_part_cosine_bound fun j => formHeight_1 ![a j / a j₀]
      _ ≤ ∑ j' ∈ I, formHeight_1 ![a j' / a j₀] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => form_height_nonneg_1 _
  have hxj : x' (e.symm ⟨j, hjm⟩) = x j := by simp [x']
  calc formHeight_1 ![x j] ≤ formHeight_1 x' := hxj ▸ form_height_single_le x' (e.symm ⟨j, hjm⟩)
    _ ≤ (A m d : ℝ) * (1 + formHeight_1 a' + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T)) := hB
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_861

end w_arith.Roth_1.Subspace_1
