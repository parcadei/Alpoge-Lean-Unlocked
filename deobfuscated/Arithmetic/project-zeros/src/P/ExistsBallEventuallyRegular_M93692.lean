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
  classical
  induction s using Finset.induction_on with
  | empty => rw [configuration_space.filtration_sum_empty, configuration_space.filtration_sum_empty, configuration_space.eval_weighted_scale_eq_self hξ]
  | @insert a s ha ih => rw [configuration_space.configuration_sum_insert, configuration_space.configuration_sum_insert, configuration_space.map_add_eq_mul_1 hξ, ih]

theorem sum_transfer_exponent (g : Equiv.Perm (local_residue_space prime_measure_index)) : (configuration_space.pol_100 s y).move g = configuration_space.pol_100 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [configuration_space.filtration_sum_empty, configuration_space.filtration_sum_empty, configuration_space.move_base_configuration]
  | @insert a s ha ih => rw [configuration_space.configuration_sum_insert, configuration_space.configuration_sum_insert, configuration_space.move_add, ih]

theorem filtration_sum_congr {s : Finset A} {y y' : A → configuration_space prime_measure_index} (h : ∀ a ∈ s, y a = y' a) :
    configuration_space.pol_100 s y = configuration_space.pol_100 s y' := by
  funext τ
  simp only [configuration_space.pol_100]
  rw [Finset.sup_congr rfl fun a ha => congrFun (h a ha) τ, Finset.inf_congr rfl fun a ha => congrFun (h a ha) τ]

theorem witt_filtration_union [DecidableEq A] (s' : Finset A) :
    configuration_space.pol_100 (s ∪ s') y = (configuration_space.pol_100 s y).add (configuration_space.pol_100 s' y) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [configuration_space.pol_100, configuration_space.add, hτ, Finset.sup_union, Finset.inf_union]

theorem witt_filtration_image [DecidableEq A'] (e : A → A') (y : A' → configuration_space prime_measure_index) :
    configuration_space.pol_100 (s.image e) y = configuration_space.pol_100 s fun a => y (e a) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [configuration_space.pol_100, hτ, Finset.sup_image, Finset.inf_image, Function.comp_def]

theorem sum_sigma_1 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → configuration_space prime_measure_index) :
    configuration_space.pol_100 (s.sigma t) y = configuration_space.pol_100 s fun a => configuration_space.pol_100 (t a) fun b => y ⟨a, b⟩ := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [configuration_space.pol_100, hτ, Finset.sup_sigma, Finset.inf_sigma]

theorem filtration_sum_product (t : Finset A') (y : A × A' → configuration_space prime_measure_index) :
    configuration_space.pol_100 (s ×ˢ t) y = configuration_space.pol_100 s fun a => configuration_space.pol_100 t fun b => y (a, b) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [configuration_space.pol_100, hτ, Finset.sup_product_left, Finset.inf_product_left]

variable {s y} {B : A → Finset prime_measure_index}

theorem norm_sq_disjoint_sum (h : ∀ a ∈ s, (y a).FiniteLeftContinuousFiltration (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (configuration_space.pol_100 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := configuration_space.norm_sq_disjoint_sum s y B h hd

theorem observable_sum_of_disjoint_supports (W : PositiveUnitWeights) (h : ∀ a ∈ s, (y a).FiniteLeftContinuousFiltration (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.exists_ball_eventually_regular (configuration_space.pol_100 s y) = configuration_space.pol_100 s fun a => W.exists_ball_eventually_regular (y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [configuration_space.filtration_sum_empty, configuration_space.filtration_sum_empty, W.homogeneous_linear_eval_zero]
  | @insert a s ha ih =>
    have h' : ∀ b ∈ s, (y b).FiniteLeftContinuousFiltration (B b) := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    have hdis : Disjoint (B a) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun b hb =>
      hd (by simp) (by simp [hb]) fun hab => ha (hab ▸ hb)
    rw [configuration_space.configuration_sum_insert, configuration_space.configuration_sum_insert, W.regular_map_add (h a (mem_insert_self a s)) (configuration_space.finite_filtration_sum_of_disjoint s y B h' hd') hdis,
      ih h' hd']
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
    ((𝓕.φ a (x (𝓕.j a))).eval_weighted_homogeneous_scale (𝓕.w a)).FiniteLeftContinuousFiltration (𝓕.B a) :=
  ((𝓕.copy a ha).finite_filtration_move (hx _)).eval_weighted_homogeneous_scale (𝓕.pos a ha)

theorem finite_filtration_bi_union (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.exists_ball_eventually_regular t x).FiniteLeftContinuousFiltration (t.biUnion 𝓕.B) :=
  configuration_space.finite_filtration_sum_of_disjoint t _ 𝓕.B (fun _ ha => 𝓕.scaled_evaluation_filtration_continuous hx (ht ha)) (𝓕.disjoint_span_image_1.subset (coe_subset.2 ht))

theorem norm_sq_eq_weighted_sum (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.exists_ball_eventually_regular t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  unfold exists_ball_eventually_regular
  rw [norm_sq_disjoint_sum (fun _ ha => 𝓕.scaled_evaluation_filtration_continuous hx (ht ha)) (𝓕.disjoint_span_image_1.subset (coe_subset.2 ht))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hc := 𝓕.copy a (ht ha)
  rw [configuration_space.EventualResidueModel.norm_scale_1 ⟨_, hc.finite_filtration_move (hx _)⟩ (𝓕.pos a (ht ha)), hc.norm (hx _), mul_pow]

theorem configuration_split_add [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → configuration_space prime_measure_index) :
    𝓕.exists_ball_eventually_regular 𝓕.s x = (𝓕.exists_ball_eventually_regular t x).add (𝓕.exists_ball_eventually_regular (𝓕.s \ t) x) := by
  unfold exists_ball_eventually_regular
  rw [← ConfigurationIndex.witt_filtration_union, union_sdiff_of_subset ht]

theorem disjoint_bi_union_complement [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) := by
  refine (disjoint_biUnion_left _ _ _).2 fun a ha => (disjoint_biUnion_right _ _ _).2 fun b hb => ?_
  have hb' := mem_sdiff.1 hb
  exact 𝓕.disjoint_span_image_1 (ht ha) hb'.1 fun hab => hb'.2 (hab ▸ ha)

theorem exists_admissible_permutation [DecidableEq A'] (𝓖 : witt_homogeneous_certificate I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, admissible_permutation g ∧ ∀ x : Fin m → configuration_space prime_measure_index, (∀ j, (x j).FiniteLeftContinuousFiltration (I j)) →
      (𝓕.exists_ball_eventually_regular t x).move g = 𝓖.exists_ball_eventually_regular (t.image e) x := by
  have he : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, hg, hφ⟩ := glue_disjoint_filtration_maps (s := t) (I := fun a => I (𝓕.j a)) (φ := 𝓕.φ)
    (φ' := fun a => 𝓖.φ (e a)) (B := 𝓕.B) (B' := fun a => 𝓖.B (e a))
    (fun a ha => 𝓕.copy a (ht ha))
    (fun a ha => by rw [← hj a ha]; exact 𝓖.copy (e a) (he a ha))
    (𝓕.disjoint_span_image_1.subset (coe_subset.2 ht))
    (fun a ha b hb hab => 𝓖.disjoint_span_image_1 (he a ha) (he b hb) (inj.ne hab))
  refine ⟨g, hg, fun x hx => ?_⟩
  unfold exists_ball_eventually_regular
  rw [sum_transfer_exponent, ConfigurationIndex.witt_filtration_image]
  refine ConfigurationIndex.filtration_sum_congr fun a ha => ?_
  rw [configuration_space.exists_uniform_ultrafilter_bound, hφ a ha _ (hx _), hj a ha, hw a ha]
end witt_homogeneous_certificate

private theorem disjoint_initial_term_images {I I' : Finset prime_measure_index} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) (I'.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c')) := by
  rw [disjoint_left]
  rintro _ hz hz'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨n', hn', he⟩ := mem_image.1 hz'
  have lie_bracket_eq_zero_of_ne : ((n'.1, Nat.pair c' n'.2) : ℕ × ℕ) = (n.1, Nat.pair c n.2) := he
  obtain ⟨h1, h2⟩ := Prod.mk.inj lie_bracket_eq_zero_of_ne
  obtain ⟨rfl, h3⟩ := Nat.pair_eq_pair.1 h2
  obtain rfl : n' = n := @Prod.ext ℕ ℕ n' n h1 h3
  rcases h with h | h
  · exact disjoint_left.1 h hn hn'
  · exact h rfl

variable (W : PositiveUnitWeights) (c : DisjointPrimeBlocks m) {x : Fin m → configuration_space prime_measure_index}

theorem pairwise_disjoint_initial_images : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (prime_measure_index.exists_map_of_aeval_eq_zero_iff a.2) := by
  intro a _ b _ hab
  by_cases h : a.2 = b.2
  · exact disjoint_initial_term_images (Or.inl (c.disjoint_span_image_1 fun h1 => hab (Prod.ext h1 h)))
  · exact disjoint_initial_term_images (Or.inr h)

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
  rw [configuration_space.of_fn_list_eq_univ_sum, observable_sum_of_disjoint_supports W (B := c.I) (fun j _ => hx j) (fun _ _ _ _ hab => c.disjoint_span_image_1 hab)]
  unfold witt_homogeneous_certificate.exists_ball_eventually_regular
  rw [show (finite_family_of_curried_bounds W c).s = univ ×ˢ W.s from rfl, ConfigurationIndex.filtration_sum_product]
  rfl

theorem pairwise_disjoint_refined_images (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (prime_measure_index.exists_map_of_aeval_eq_zero_iff a.2.2) := by
  rintro ⟨j, k, n⟩ _ ⟨j', k', n'⟩ _ hab
  by_cases hn : n = n'
  · subst hn
    refine disjoint_initial_term_images (Or.inl (@c.linear_independence ⟨j, k⟩ ⟨j', k'⟩ ?_))
    rintro ⟨⟩
    exact hab rfl
  · exact disjoint_initial_term_images (Or.inr hn)

theorem one_div_sqrt_pos (j : Fin m) : 0 < 1 / √(c.q j) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def exists_joint_modular_model : witt_homogeneous_certificate c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).nonempty_limit_model_reindex a.2.2
  B a := (c.I' a.1 a.2.1).image (prime_measure_index.exists_map_of_aeval_eq_zero_iff a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (one_div_sqrt_pos c _)
  copy a _ := (configuration_map_reindex a.2.2 _).comp (configuration_map_move c a.1 a.2.1)
  disjoint_span_image_1 := pairwise_disjoint_refined_images c _

theorem joint_model_step_eq (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) : W.exists_ball_eventually_regular (c.pow x) = (exists_joint_modular_model W c).exists_ball_eventually_regular (exists_joint_modular_model W c).s x := by
  have hy : ∀ a ∈ (univ : Finset (Σ j, Fin (c.q j))),
      (((x a.1).move (c.g a.1 a.2).1).eval_weighted_homogeneous_scale (1 / √(c.q a.1))).FiniteLeftContinuousFiltration (c.I' a.1 a.2) :=
    fun a _ => ((configuration_map_move c a.1 a.2).finite_filtration_move (hx a.1)).eval_weighted_homogeneous_scale (one_div_sqrt_pos c a.1)
  have ten_101 : c.pow x = configuration_space.pol_100 univ fun a : Σ j, Fin (c.q j) =>
      ((x a.1).move (c.g a.1 a.2).1).eval_weighted_homogeneous_scale (1 / √(c.q a.1)) := by
    unfold DisjointPrimeBlocks.pow
    rw [configuration_space.of_fn_list_eq_univ_sum, ← univ_sigma_univ, ConfigurationIndex.sum_sigma_1]
    refine ConfigurationIndex.filtration_sum_congr fun j _ => ?_
    rw [configuration_space.of_fn_list_eq_univ_sum, weighted_log_sum_bound _ _ (one_div_sqrt_pos c j)]
  rw [ten_101, observable_sum_of_disjoint_supports W hy fun _ _ _ _ hab => c.linear_independence hab]
  unfold witt_homogeneous_certificate.exists_ball_eventually_regular
  rw [show (exists_joint_modular_model W c).s = univ.sigma fun _ => univ ×ˢ W.s from rfl, ConfigurationIndex.sum_sigma_1, ← univ_sigma_univ,
    ConfigurationIndex.sum_sigma_1]
  refine ConfigurationIndex.filtration_sum_congr fun j _ => ?_
  rw [ConfigurationIndex.filtration_sum_product]
  refine ConfigurationIndex.filtration_sum_congr fun k _ => ?_
  rw [W.regular_map_weighted_scale (one_div_sqrt_pos c j), PositiveUnitWeights.exists_ball_eventually_regular, weighted_log_sum_bound _ _ (one_div_sqrt_pos c j)]
  refine ConfigurationIndex.filtration_sum_congr fun n _ => ?_
  rw [configuration_space.weighted_scale_mul_1, mul_comm]
  rfl

end Ari_102.ConfigurationIndex
