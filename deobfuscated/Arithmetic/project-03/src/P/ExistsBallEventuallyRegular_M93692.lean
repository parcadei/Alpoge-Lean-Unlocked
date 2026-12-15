module

public import P.ExistsAnalyticInverseAdd_M58792

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.ConfigurationIndex
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → configuration_space prime_measure_index)

theorem weighted_log_sum_bound {ξ : ℝ} (hξ : 0 < ξ) : (configuration_space.pol_100 s y).eval_weighted_homogeneous_scale ξ = configuration_space.pol_100 s fun a => (y a).eval_weighted_homogeneous_scale ξ := by
  funext t
  simp only [configuration_space.eval_weighted_homogeneous_scale, configuration_space.pol_100, div_le_iff₀ hξ, zero_mul]

theorem sum_transfer_exponent (g : Equiv.Perm (local_residue_space prime_measure_index)) : (configuration_space.pol_100 s y).move g = configuration_space.pol_100 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [configuration_space.filtration_sum_empty, configuration_space.filtration_sum_empty, configuration_space.move_base_configuration]
  | insert a s _ ih => rw [configuration_space.configuration_sum_insert, configuration_space.configuration_sum_insert, configuration_space.move_add, ih]

theorem filtration_sum_congr {s : Finset A} {y y' : A → configuration_space prime_measure_index} (h : ∀ a ∈ s, y a = y' a) :
    configuration_space.pol_100 s y = configuration_space.pol_100 s y' := by
  funext t
  rw [configuration_space.pol_100, configuration_space.pol_100, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem witt_filtration_union [DecidableEq A] (s' : Finset A) :
    configuration_space.pol_100 (s ∪ s') y = (configuration_space.pol_100 s y).add (configuration_space.pol_100 s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [configuration_space.pol_100, configuration_space.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem witt_filtration_image [DecidableEq A'] (e : A → A') (y : A' → configuration_space prime_measure_index) :
    configuration_space.pol_100 (s.image e) y = configuration_space.pol_100 s fun a => y (e a) := by
  funext t
  simp only [configuration_space.pol_100, sup_image, inf_image, Function.comp_def]

theorem sum_sigma_1 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → configuration_space prime_measure_index) :
    configuration_space.pol_100 (s.sigma t) y = configuration_space.pol_100 s fun a => configuration_space.pol_100 (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [configuration_space.pol_100, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem filtration_sum_product (t : Finset A') (y : A × A' → configuration_space prime_measure_index) :
    configuration_space.pol_100 (s ×ˢ t) y = configuration_space.pol_100 s fun a => configuration_space.pol_100 t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [configuration_space.pol_100, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset prime_measure_index}

private theorem filtration_disjointness [DecidableEq A] (h : ∀ a ∈ s, (y a).FiniteLeftContinuousFiltration (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).FiniteLeftContinuousFiltration I → (configuration_space.pol_100 s y).FiniteLeftContinuousFiltration I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (configuration_space.finite_filtration_sum_of_disjoint s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem norm_sq_disjoint_sum (h : ∀ a ∈ s, (y a).FiniteLeftContinuousFiltration (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (configuration_space.pol_100 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine filtration_disjointness h hd (p := fun s => (configuration_space.pol_100 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [configuration_space.filtration_sum_empty, (configuration_space.EventualResidueModel.place_norm_eq_zero_iff ⟨∅, configuration_space.empty_configuration_filtration⟩).2 rfl]
    simp
  · intro a s I I' ha on finset_condition_4 hd ih
    rw [configuration_space.configuration_sum_insert, configuration_space.norm_add_sq_of_disjoint on finset_condition_4 hd, ih, sum_insert ha]

theorem observable_sum_of_disjoint_supports (W : PositiveUnitWeights) (h : ∀ a ∈ s, (y a).FiniteLeftContinuousFiltration (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.exists_ball_eventually_regular (configuration_space.pol_100 s y) = configuration_space.pol_100 s fun a => W.exists_ball_eventually_regular (y a) := by
  classical
  refine filtration_disjointness h hd (p := fun s => W.exists_ball_eventually_regular (configuration_space.pol_100 s y) = configuration_space.pol_100 s fun a => W.exists_ball_eventually_regular (y a)) ?_ ?_
  · rw [configuration_space.filtration_sum_empty, configuration_space.filtration_sum_empty, W.homogeneous_linear_eval_zero]
  · intro a s I I' _ on finset_condition_4 hd ih
    rw [configuration_space.configuration_sum_insert, configuration_space.configuration_sum_insert, W.regular_map_add on finset_condition_4 hd, ih]
end Sum

variable {m : ℕ}

structure witt_homogeneous_certificate (I : Fin m → Finset prime_measure_index) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → configuration_space prime_measure_index → configuration_space prime_measure_index
  B : A → Finset prime_measure_index
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, configuration_map_condition (φ a) (I (j a)) (B a)
  disjoint_span_image_1 : (s : Set A).PairwiseDisjoint B

namespace witt_homogeneous_certificate
variable {I : Fin m → Finset prime_measure_index} {A A' : Type} (𝓕 : witt_homogeneous_certificate I A) {t : Finset A} {x : Fin m → configuration_space prime_measure_index}

def exists_ball_eventually_regular (t : Finset A) (x : Fin m → configuration_space prime_measure_index) : configuration_space prime_measure_index :=
  configuration_space.pol_100 t fun a => (𝓕.φ a (x (𝓕.j a))).eval_weighted_homogeneous_scale (𝓕.w a)

private theorem scaled_evaluation_filtration_continuous (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).eval_weighted_homogeneous_scale (𝓕.w a)).FiniteLeftContinuousFiltration (𝓕.B a) := ((𝓕.copy a ha).finite_filtration_move (hx _)).eval_weighted_homogeneous_scale (𝓕.pos a ha)

theorem finite_filtration_bi_union (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.exists_ball_eventually_regular t x).FiniteLeftContinuousFiltration (t.biUnion 𝓕.B) :=
  configuration_space.finite_filtration_sum_of_disjoint t _ _ (fun _ ha => 𝓕.scaled_evaluation_filtration_continuous hx (ht ha)) (𝓕.disjoint_span_image_1.subset ht)

theorem norm_sq_eq_weighted_sum (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.exists_ball_eventually_regular t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [exists_ball_eventually_regular, norm_sq_disjoint_sum (fun _ ha => 𝓕.scaled_evaluation_filtration_continuous hx (ht ha)) (𝓕.disjoint_span_image_1.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [configuration_space.EventualResidueModel.norm_scale_1 ⟨_, (𝓕.copy a (ht ha)).finite_filtration_move (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem configuration_split_add [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → configuration_space prime_measure_index) :
    𝓕.exists_ball_eventually_regular 𝓕.s x = (𝓕.exists_ball_eventually_regular t x).add (𝓕.exists_ball_eventually_regular (𝓕.s \ t) x) := by
  rw [exists_ball_eventually_regular, exists_ball_eventually_regular, exists_ball_eventually_regular, ← witt_filtration_union, union_sdiff_of_subset ht]

theorem disjoint_bi_union_complement [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.disjoint_span_image_1 (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem exists_admissible_permutation [DecidableEq A'] (𝓖 : witt_homogeneous_certificate I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, admissible_permutation g ∧ ∀ x : Fin m → configuration_space prime_measure_index, (∀ j, (x j).FiniteLeftContinuousFiltration (I j)) →
      (𝓕.exists_ball_eventually_regular t x).move g = 𝓖.exists_ball_eventually_regular (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, exists_polynomial_lift_with_support, hg⟩ := glue_disjoint_filtration_maps (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.disjoint_span_image_1.subset ht) fun a ha b hb ne => 𝓖.disjoint_span_image_1 (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, exists_polynomial_lift_with_support, fun x hx => ?_⟩
  rw [exists_ball_eventually_regular, exists_ball_eventually_regular, sum_transfer_exponent, witt_filtration_image]
  exact filtration_sum_congr fun a ha => by rw [configuration_space.exists_uniform_ultrafilter_bound, hg a ha _ (hx _), hj a ha, hw a ha]
end witt_homogeneous_certificate

private theorem disjoint_initial_term_images {I I' : Finset prime_measure_index} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) (I'.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := prime_measure_index.initial_term_injective e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : PositiveUnitWeights) (c : DisjointPrimeBlocks m) {x : Fin m → configuration_space prime_measure_index}

theorem pairwise_disjoint_initial_images : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (prime_measure_index.exists_map_of_aeval_eq_zero_iff a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact disjoint_initial_term_images (or_iff_not_imp_right.2 fun e => c.disjoint_span_image_1 fun e' => ne (Prod.ext e' (not_not.1 e)))

def finite_family_of_curried_bounds : witt_homogeneous_certificate c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := configuration_space.nonempty_limit_model_reindex a.2
  B a := (c.I a.1).image (prime_measure_index.exists_map_of_aeval_eq_zero_iff a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := configuration_map_reindex _ _
  disjoint_span_image_1 := pairwise_disjoint_initial_images W c

theorem curried_family_step_eq (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) :
    W.exists_ball_eventually_regular (configuration_space.combine_configurations (List.ofFn x)) = (finite_family_of_curried_bounds W c).exists_ball_eventually_regular (finite_family_of_curried_bounds W c).s x := by
  rw [configuration_space.of_fn_list_eq_univ_sum, observable_sum_of_disjoint_supports W (fun j _ => hx j) fun _ _ _ _ ne => c.disjoint_span_image_1 ne]
  exact (filtration_sum_product univ W.s fun a => ((x a.1).nonempty_limit_model_reindex a.2).eval_weighted_homogeneous_scale (W.w a.2)).symm

theorem pairwise_disjoint_refined_images (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (prime_measure_index.exists_map_of_aeval_eq_zero_iff a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine disjoint_initial_term_images (or_iff_not_imp_right.2 fun e => c.linear_independence (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem one_div_sqrt_pos (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def exists_joint_modular_model : witt_homogeneous_certificate c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).nonempty_limit_model_reindex a.2.2
  B a := (c.I' a.1 a.2.1).image (prime_measure_index.exists_map_of_aeval_eq_zero_iff a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (one_div_sqrt_pos c _)
  copy _ _ := (configuration_map_reindex _ _).comp (configuration_map_move c _ _)
  disjoint_span_image_1 := pairwise_disjoint_refined_images c _

theorem joint_model_step_eq (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) : W.exists_ball_eventually_regular (c.pow x) = (exists_joint_modular_model W c).exists_ball_eventually_regular (exists_joint_modular_model W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).FiniteLeftContinuousFiltration (c.I' j k) := fun j k => (configuration_map_move c j k).finite_filtration_move (hx j)
  have disjoint_span_image_1 : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.linear_independence (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have linear_independence : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.linear_independence (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [DisjointPrimeBlocks.pow, configuration_space.of_fn_list_eq_univ_sum]
  rw [observable_sum_of_disjoint_supports W (fun j _ => (configuration_space.finite_filtration_sum_of_disjoint _ _ _ (fun k _ => on j k) (disjoint_span_image_1 j)).eval_weighted_homogeneous_scale (one_div_sqrt_pos c j)) linear_independence]
  refine Eq.trans (filtration_sum_congr fun j _ => ?_) (sum_sigma_1 _ _ _).symm
  rw [W.regular_map_weighted_scale (one_div_sqrt_pos c j), observable_sum_of_disjoint_supports W (fun k _ => on j k) (disjoint_span_image_1 j), weighted_log_sum_bound _ _ (one_div_sqrt_pos c j),
    filtration_sum_product]
  refine filtration_sum_congr fun k _ => ?_
  rw [PositiveUnitWeights.exists_ball_eventually_regular, weighted_log_sum_bound _ _ (one_div_sqrt_pos c j)]
  exact filtration_sum_congr fun n _ => by rw [configuration_space.weighted_scale_mul_1, mul_comm]; rfl

end Ari_102.ConfigurationIndex
