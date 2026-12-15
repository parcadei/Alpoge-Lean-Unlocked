module

public import P.TensorPowerHeightBound_M38209
public import P.QuadraticFormSubLe_M88238

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteIntegral
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section h_arg_2028
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem rational_weight_compatibility_symm (h : rational_weight_compatibility S T) : rational_weight_compatibility T S := ⟨h.2, h.1⟩

theorem rational_weight_compatibility_trans {U : (∀ v, Z v) → ℚ} (h : rational_weight_compatibility S T) (h' : rational_weight_compatibility T U) : rational_weight_compatibility S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem kernel_generator_comparison {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : rational_weight_compatibility S T) (h' : rational_weight_compatibility S' T') :
    rational_weight_compatibility (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := ⟨h.1.exists_bounded_integer_kernel_generators h'.1, h.2.exists_bounded_integer_kernel_generators h'.2⟩

theorem ne_zero_of_weight_compatibility (h : rational_weight_compatibility S T) (hT : T ≠ 0) : S ≠ 0 := h.2.exists_residue_specialization.local_factor_congruence hT

theorem differential_order_mono_2 (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → double_block_equiv} {c : ℝ}
    (hT : differential_order_condition G T y c) : differential_order_condition G S y c :=
  (differential_order_condition.exists_countable_compatible_extension (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end h_arg_2028

def finite_family_weight (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def weighted_flat_condition (T : (∀ v, X v) → ℚ) (y : V → double_block_equiv) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (satisfies_polynomial_system_1 Wo : V → Type) (_ : ∀ v, Fintype (satisfies_polynomial_system_1 v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ),
    rational_weight_compatibility O T ∧ rational_family_order_bound O ord h ∧ ∀ G ∈ 𝒢, differential_order_condition G O y (finite_family_weight Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → double_block_equiv} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem weighted_flat_condition.congr (hS : weighted_flat_condition S y ord h j 𝒢) (e : rational_weight_compatibility S T) : weighted_flat_condition T y ord h j 𝒢 :=
  let ⟨satisfies_polynomial_system_1, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨satisfies_polynomial_system_1, Wo, i₁, i₂, O, rational_weight_compatibility_trans hO e, hc⟩

omit [DecidableEq V] in
private theorem family_size_prod {Wo h_arg_2459 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_arg_2459 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, h_arg_2459 v) : finite_family_weight (fun v => Wo v × h_arg_2459 v) = finite_family_weight Wo + finite_family_weight h_arg_2459 := by
  rw [finite_family_weight, finite_family_weight, finite_family_weight, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem weighted_flat_condition.exists_bounded_integer_kernel_generators (hS : weighted_flat_condition S y ord h j 𝒢) (hT : weighted_flat_condition T y ord h' j' 𝒢) (hS0 : S ≠ 0) (adj_101 : T ≠ 0) :
    weighted_flat_condition (exists_bounded_integer_kernel_generators S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨satisfies_polynomial_system_1, Wo, _, _, O, hO, hc, h_loc_3150⟩ := hS
  obtain ⟨h_arg_2154, h_arg_2459, _, _, O', h_loc_12522, hc', h_loc_6734⟩ := hT
  have h0 := ne_zero_of_weight_compatibility hO hS0
  have h_loc_23187 := ne_zero_of_weight_compatibility h_loc_12522 adj_101
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h_loc_23187
  have he : ∀ z, order_bound_add O O' z = Ari_102.exists_bounded_integer_kernel_generators O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, order_bound_add O O', rational_weight_compatibility_trans (rational_weight_compatibility.finite_blowup_sequence_of_relation _ he) (kernel_generator_comparison hO h_loc_12522),
    hc.order_bound_add hc', fun G hG => differential_order_mono_2 _ he ?_⟩
  rw [family_size_prod (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (h_loc_3150 G hG).exists_bounded_integer_kernel_generators h0 h_loc_23187 (h_loc_6734 G hG)

def exists_uniform_differential_point_bound (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem conditional_projection_of_not {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    exists_uniform_differential_point_bound p M x = x.1 h := dite_eq_right h

instance fintype_prop_arrow (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem card_prop_arrow_of_true {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem subsingleton_arrow_of_not {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem card_fun_of_not {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := subsingleton_arrow_of_not h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem finite_family_weight_eq_sum_log_card (out : V → Prop) [DecidablePred out] :
    finite_family_weight (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [finite_family_weight, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with wed_100
  · rw [card_prop_arrow_of_true wed_100]
  · simp [card_fun_of_not wed_100]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem weighted_split_product {U : Finset V} {s : V} (hs : s ∈ U) (h_loc_11950 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    rational_family_order_bound (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => finite_product_integrality U fun v => exists_uniform_differential_point_bound _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if exists_uniform_differential_point_bound _ M (x v) = exists_uniform_differential_point_bound _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases wed_100 : v = s ∨ v ∉ U
    · simp only [wed_100, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 wed_100
      simp only [conditional_projection_of_not wed_100, h1, h2 s (h_loc_11950 v (not_not.1 hvU) hvs)]
  · by_cases wed_100 : v = s ∨ v ∉ U
    · simp only [ite_eq_left wed_100, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [card_fun_of_not (not_not.2 wed_100), Nat.cast_one]
    · simp only [ite_eq_right wed_100, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 wed_100).1),
        conditional_projection_of_not wed_100, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, finite_product_integrality]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases wed_100 : v = s ∨ v ∉ U
      · exact ite_eq_left wed_100
      · rw [ite_eq_right wed_100, ite_eq_left (hx v (not_not.1 (not_or.1 wed_100).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem weighted_flat_of_injective_order [Nonempty V] [Nonempty M] (h_loc_11950 : Function.Injective ord) (U : Finset V) :
    weighted_flat_condition (finite_product_integrality (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : finite_product_integrality (A := M) U = finite_product_integrality {t} := funext fun z => by simp [finite_product_integrality, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this h_loc_11950 {t} (singleton_nonempty t)
  obtain ⟨s, hs, stable_subspace_of_commuting_span⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, rational_weight_compatibility.finite_blowup_sequence_of_relation (fun v => exists_uniform_differential_point_bound _ M) fun _ => rfl,
    weighted_split_product hs fun v wed_100 hvs => (stable_subspace_of_commuting_span v wed_100).lt_of_ne fun h => hvs (h_loc_11950 h).symm,
    fun G _ => differential_order_mono_2 (fun v => exists_uniform_differential_point_bound _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, finite_family_weight_eq_sum_log_card (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact differential_order_of_product G hU y

end unit

private theorem weighted_family_composition [Nonempty V] (h_loc_11950 : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, weighted_flat_condition (T i) y ord 0 0 𝒢) : weighted_flat_condition (family_comparison_of_pointwise T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (weighted_flat_of_injective_order (M := Unit) h_loc_11950 ∅).congr (rational_weight_compatibility.finite_blowup_sequence_of_relation (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [finite_product_integrality, family_comparison_of_pointwise]
  | succ m ih =>
    have h := (hT 0).exists_bounded_integer_kernel_generators (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (product_form_ne_zero fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (rational_weight_compatibility_symm (rational_weight_compatibility.finite_blowup_sequence_of_relation (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem weighted_flat_condition_zero [Nonempty V] (h_loc_11950 : Function.Injective ord) (z : WeightedFiniteSets V) : weighted_flat_condition z.exists_ring_model_of_product_independence y ord 0 0 𝒢 :=
  weighted_family_composition h_loc_11950 (fun _ => finite_assignment_bound _) fun _ => weighted_flat_of_injective_order h_loc_11950 _

theorem valuation_aeval_bound (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v wed_100 => by simp [wed_100]⟩
  by_cases hu : u = t <;> by_cases wed_100 : v = t <;> simp_all [Fin.ext_iff.symm]

theorem exists_weighted_differential_bound (h_loc_11950 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (h_loc_3150 : ∀ G ∈ 𝒢, differential_order_condition G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : weighted_flat_condition S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (exists_uniform_differential_point_bound (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (exists_uniform_differential_point_bound _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases wed_100 : v = t
      · subst wed_100
        simpa [B] using hA x hx
      · simp [B, wed_100]
    exact ⟨(exists_uniform_differential_point_bound _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := subsingleton_arrow_of_not (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨tensor_comparison.sub' e fun _ => rfl, tensor_comparison.exists_countable_compatible_extension e he (fun _ => rfl) hrange⟩,
    fiber_sum_exponential_bound h_loc_11950 t ht (fun v wed_100 => subsingleton_arrow_of_not wed_100 _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (differential_order_condition.exists_countable_compatible_extension e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [finite_family_weight_eq_sum_log_card (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using h_loc_3150 G hG

end Ari_102.FiniteConfigurations.FiniteIntegral
