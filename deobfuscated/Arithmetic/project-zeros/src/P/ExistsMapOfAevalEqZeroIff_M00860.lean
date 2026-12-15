module

public import P.ExistsBoundAfterMatrixMap_M40621

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.Moc_101
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def exists_map_of_aeval_eq_zero_iff (a : ι → Moc_101 A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o :=
  Option.rec i fun p =>
    Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
      p.1 p.2

section emb
variable {a : ι → Moc_101 A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem initial_term_some (l) : exists_map_of_aeval_eq_zero_iff a i y (some ⟨i, l⟩) = some (y l) := by
  simp [exists_map_of_aeval_eq_zero_iff]; rfl

open Classical in
theorem tagged_coordinates_ne_zero (h : j ≠ i) (l) : exists_map_of_aeval_eq_zero_iff a i y (some ⟨j, l⟩) = none := by
  simp [exists_map_of_aeval_eq_zero_iff, Function.update_of_ne h]; rfl

theorem configuration_domain_iff {z : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o} : z = exists_map_of_aeval_eq_zero_iff a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun j l h => tagged_coordinates_ne_zero y h l, initial_term_some y⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  funext o
  rcases o with _ | ⟨j, l⟩
  · exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [h2, initial_term_some]
  · rw [h1 j l h, tagged_coordinates_ne_zero y h]

theorem initial_term_embedding_injective : Function.Injective (exists_map_of_aeval_eq_zero_iff a i) := by
  exact fun y y' h => funext fun l =>
    Option.some_injective _ ((initial_term_some y l).symm.trans ((congrFun h _).trans (initial_term_some y' l)))

theorem norm_initial_eq : (eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card (exists_map_of_aeval_eq_zero_iff a i y) = (a i).norm_sum_le_homogeneous_card y := by
  show ∑ o : Option (Σ j, (a j).L), (eval_sum_elim_eq_algebra_map_mul a).wt o (exists_map_of_aeval_eq_zero_iff a i y o) + 0 = _
  rw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i (fun j _ h => sum_eq_zero fun l _ =>
    (congrArg ((eval_sum_elim_eq_algebra_map_mul a).wt _) (tagged_coordinates_ne_zero y h l)).trans rfl) (by simp), add_zero, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun l _ => (congrArg ((eval_sum_elim_eq_algebra_map_mul a).wt _) (initial_term_some y l)).trans rfl) rfl
end emb

theorem transfer_sum_apply (a : ι → Moc_101 A) (ω : ι × A) (z) :
    (eval_sum_elim_eq_algebra_map_mul a).T ω z = ∑ y, exists_bounded_eliminant_of_invariant_family (z = exists_map_of_aeval_eq_zero_iff a ω.1 y) * (a ω.1).T ω.2 y := by
  simp only [configuration_domain_iff, indicator_and, mul_assoc]
  simp only [eval_sum_elim_eq_algebra_map_mul, FiniteVariableFamily.partial_assignment_value, ite_eq_indicator_mul, mul_sum]

theorem block_tensor_apply_embedding (a : ι → Moc_101 A) (i : ι) (ω : A) (y) :
    (eval_sum_elim_eq_algebra_map_mul a).T (i, ω) (exists_map_of_aeval_eq_zero_iff a i y) = (a i).T ω y := by
  rw [transfer_sum_apply]; simp only [initial_term_embedding_injective.eq_iff, sum_indicator_mul_eq]

theorem exists_embedding_of_subset {a : ι → Moc_101 A} {ω : ι × A} {z} (h : (eval_sum_elim_eq_algebra_map_mul a).T ω z ≠ 0) :
    ∃ y, z = exists_map_of_aeval_eq_zero_iff a ω.1 y := by
  rw [transfer_sum_apply] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, indicator_ne_zero_iff.1 (left_ne_zero_of_mul hy)⟩

theorem configuration_zero_of_label_ne {a : ι → Moc_101 A} {ω : ι × A} {z : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o} (h : z none ≠ ω.1) :
    (eval_sum_elim_eq_algebra_map_mul a).T ω z = 0 := by
  exact if_neg h

theorem sum_eq_fiber_sum [Fintype A] (a : ι → Moc_101 A) (f : ι × A → ℚ) (z : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) :
    ∑ α, f α * (eval_sum_elim_eq_algebra_map_mul a).T α z = ∑ ω, f (z none, ω) * (eval_sum_elim_eq_algebra_map_mul a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single (show ι from z none) (fun b _ hb => sum_eq_zero fun ω _ => by
    rw [configuration_zero_of_label_ne (ω := (b, ω)) (Ne.symm hb), mul_zero]) fun h => absurd (mem_univ _) h

theorem coordinate_block_mem (a : ι → Moc_101 A) (i : ι) :
    (fun z y => exists_bounded_eliminant_of_invariant_family (z = exists_map_of_aeval_eq_zero_iff a i y)) ∈ block_function_submonoid (eval_sum_elim_eq_algebra_map_mul a).X (a i).X (eval_sum_elim_eq_algebra_map_mul a).d (a i).d := by
  refine block_kernel_compatible_forall (eval_sum_elim_eq_algebra_map_mul a).d (fun o z y => z o = exists_map_of_aeval_eq_zero_iff a i y o) (fun o x₁ x₂ y₁ y₂ h h' => ?_)
    fun _ _ => funext_iff
  have : exists_map_of_aeval_eq_zero_iff a i y₁ o = exists_map_of_aeval_eq_zero_iff a i y₂ o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    rcases eq_or_ne j i with rfl | hj
    · rw [initial_term_some, initial_term_some, h' l rfl]
    · rw [tagged_coordinates_ne_zero _ hj, tagged_coordinates_ne_zero _ hj]
  dsimp only
  rw [h o rfl, this]

theorem product_local_component (a : ι → Moc_101 A) (i : ι) : ((eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.mk i)).Loc (a i) := by
  exact ⟨_, coordinate_block_mem a i, fun ω z => transfer_sum_apply a (i, ω) z, fun ω z y _ h => by
    obtain rfl := indicator_ne_zero_iff.1 h; exact (norm_initial_eq y).le⟩

theorem block_restriction_local (a : ι → Moc_101 A) (i : ι) : (a i).Loc ((eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.mk i)) := by
  refine Loc.transfer_of_finite_expansion (P := fun _ => ∀ l, (a i).X l) (fun _ => exists_map_of_aeval_eq_zero_iff a i) (fun ω => (a i).T ω)
    (fun ω => transfer_sum_apply a (i, ω)) (transpose_mem_block_submonoid (coordinate_block_mem a i)) (fun ω x => ?_) fun ω x y _ h => ?_
  · simp only [initial_term_embedding_injective.eq_iff, sum_indicator_eq]
  · obtain rfl := initial_term_embedding_injective (indicator_ne_zero_iff.1 h); exact (norm_initial_eq _).ge

theorem Loc.transfer_coordinate_weight_bound {a : ι → Moc_101 A} {e : Moc_101 (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, exists_bounded_eliminant_of_invariant_family (x = n ω.1 y) * (a ω.1).T ω.2 y)
    (hw : ∀ i y, e.norm_sum_le_homogeneous_card (n i y) ≤ (a i).norm_sum_le_homogeneous_card y)
    {J : Type} [Finite J] (z : J → double_block_equiv) (R : J → (∀ l, e.X l) → (∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) → Prop)
    (hR : ∀ j, block_kernel_compatibility e.d (eval_sum_elim_eq_algebra_map_mul a).d (z j) (R j))
    (h : ∀ i y x, (∀ j, R j x (exists_map_of_aeval_eq_zero_iff a i y)) ↔ x = n i y) :
    e.Loc (eval_sum_elim_eq_algebra_map_mul a) := by
  refine Loc.transfer_of_finite_expansion (P := fun ω => ∀ l, (a ω.1).X l) (fun ω => exists_map_of_aeval_eq_zero_iff a ω.1) (fun ω => (a ω.1).T ω.2)
    (transfer_sum_apply a) (block_kernel_compatible_forall z R hR fun _ _ => Iff.rfl) (fun ω x => ?_) fun ω x y _ hK => ?_
  · rw [hT]; simp only [h]
  · obtain rfl := (h _ _ _).1 (indicator_ne_zero_iff.1 hK); exact (hw _ y).trans (norm_initial_eq y).ge

theorem product_local_reindex (a : ι → Moc_101 A) (g : P → ι) :
    ((eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.map g id)).Loc (eval_sum_elim_eq_algebra_map_mul fun p => a (g p)) := by
  refine Loc.transfer_coordinate_weight_bound (fun p => exists_map_of_aeval_eq_zero_iff a (g p)) (fun ω => transfer_sum_apply a _) (fun p y => (norm_initial_eq y).le)
    (fun j : Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L) =>
      j.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun j x z => match j with
      | none => x none = g (z none)
      | some (.inl q) => z (some q) = none ∨ x (some ⟨g q.1, q.2⟩) = z (some q)
      | some (.inr q) =>
        x (some q) = none ∨ ∃ p l, (⟨g p, l⟩ : Σ i, (a i).L) = q ∧ z (some ⟨p, l⟩) ≠ none)
    ?_ fun p y x => ?_
  · rintro (_ | ⟨p, l⟩ | ⟨i, l⟩) x₁ x₂ z₁ z₂ hx hz <;> dsimp only
    · rw [hx none rfl, hz none rfl]
    · rw [hz (some ⟨p, l⟩) rfl, hx (some ⟨g p, l⟩) rfl]
    · rw [hx (some ⟨i, l⟩) rfl]
      exact propext (or_congr_right (exists_congr fun p => exists_congr fun l' =>
        and_congr_right fun h => by cases h; rw [hz (some ⟨p, l'⟩) rfl]))
  refine Iff.trans ?_ (configuration_domain_iff (z := x) y).symm
  refine ⟨fun H => ⟨H none, fun i l hi => ?_, fun l => ?_⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  · obtain h | ⟨q, l', he, hn⟩ := H (some (.inr ⟨i, l⟩))
    · exact h
    rcases eq_or_ne q p with rfl | hq
    · exact absurd (congrArg Sigma.fst he).symm hi
    · exact absurd (tagged_coordinates_ne_zero (a := fun p => a (g p)) y hq l') hn
  · obtain h | h := H (some (.inl ⟨p, l⟩)) <;> rw [initial_term_some] at h
    · exact absurd h (Option.some_ne_none _)
    · exact h
  rintro (_ | ⟨q, l⟩ | ⟨i, l⟩)
  · exact h0
  · rcases eq_or_ne q p with rfl | hq
    · exact Or.inr (by rw [initial_term_some]; exact h2 l)
    · exact Or.inl (tagged_coordinates_ne_zero (a := fun p => a (g p)) y hq l)
  · by_cases hi : i = g p
    · subst hi; exact Or.inr ⟨p, l, rfl, by rw [initial_term_some]; exact Option.some_ne_none _⟩
    · exact Or.inl (h1 i l hi)

open Classical in
private def exists_independent_subfamily_span_eq {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def local_coordinate_transfer_condition (a : ι → Moc_101 A) (i : ι) (z : double_block_equiv) (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def IncreasingRelationPath (a : ι → Moc_101 A) (i : ι) (z : double_block_equiv) (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) (y : ∀ l, (a i).X l) :
    Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def block_coordinate_condition (a : ι → Moc_101 A) (i : ι) (z : double_block_equiv) (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def configuration_pairing (a a' : ι → Moc_101 A) (i : ι)
    (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : double_block_equiv)
    (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) (x' : ∀ o, (eval_sum_elim_eq_algebra_map_mul a').X o) : ℚ :=
  exists_bounded_eliminant_of_invariant_family (local_coordinate_transfer_condition a' i z x') * exists_independent_subfamily_span_eq B (fun p => IncreasingRelationPath a i z x p.1 ∧ IncreasingRelationPath a' i z x' p.2) +
    exists_bounded_eliminant_of_invariant_family (¬local_coordinate_transfer_condition a' i z x') * exists_bounded_eliminant_of_invariant_family (block_coordinate_condition a i z x)

section factor
variable {a a' : ι → Moc_101 A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : double_block_equiv}

private theorem product_coordinate_congr {x₁ x₂ : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o} (h : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).d o = z → x₁ o = x₂ o) :
    local_coordinate_transfer_condition a i z x₁ = local_coordinate_transfer_condition a i z x₂ ∧ IncreasingRelationPath a i z x₁ = IncreasingRelationPath a i z x₂ ∧
      block_coordinate_condition a i z x₁ = block_coordinate_condition a i z x₂ := by
  have e : ∀ l, (a i).d l = z → x₁ (some ⟨i, l⟩) = x₂ (some ⟨i, l⟩) := fun l => h (some ⟨i, l⟩)
  have e0 : z = 0 → x₁ none = x₂ none := fun hz => h none hz.symm
  refine ⟨?_, funext fun y => ?_, ?_⟩ <;> simp +contextual only [local_coordinate_transfer_condition, IncreasingRelationPath, block_coordinate_condition, e, e0]

private theorem block_degree_compatibility : block_kernel_compatibility (eval_sum_elim_eq_algebra_map_mul a).d (eval_sum_elim_eq_algebra_map_mul a').d z (configuration_pairing a a' i B z) := by
  intro x₁ x₂ x₁' x₂' h h'
  obtain ⟨-, e₁, e₂⟩ := product_coordinate_congr (i := i) h
  obtain ⟨s, e₁', -⟩ := product_coordinate_congr (i := i) h'
  unfold configuration_pairing
  rw [e₁, e₂, s, e₁']

private theorem block_eliminant_embedding {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z)
    (x) (y') :
    configuration_pairing a a' i B z x (exists_map_of_aeval_eq_zero_iff a' j y') = exists_bounded_eliminant_of_invariant_family (block_coordinate_condition a i z x) := by
  have hs : ¬local_coordinate_transfer_condition a' i z (exists_map_of_aeval_eq_zero_iff a' j y') := fun ⟨h0, h1⟩ =>
    hz.elim (fun hz => hj (h0 hz).symm) fun ⟨l, hl⟩ => h1 l hl (tagged_coordinates_ne_zero y' hj l)
  rw [configuration_pairing, indicator_of_not hs, indicator_of_true hs, zero_mul, zero_add, one_mul]

private theorem increasing_path_product (x) (y' : ∀ l, (a' i).X l) :
    configuration_pairing a a' i B z x (exists_map_of_aeval_eq_zero_iff a' i y') =
    exists_independent_subfamily_span_eq B fun p => IncreasingRelationPath a i z x p.1 ∧ IncreasingRelationPath a' i z (exists_map_of_aeval_eq_zero_iff a' i y') p.2 := by
  have hs : local_coordinate_transfer_condition a' i z (exists_map_of_aeval_eq_zero_iff a' i y') :=
    ⟨fun _ => rfl, fun l _ => (initial_term_some y' l).trans_ne (Option.some_ne_none _)⟩
  rw [configuration_pairing, indicator_of_true hs, indicator_of_not (not_not.2 hs), one_mul, zero_mul, add_zero]

private theorem block_initial_term_apply (hB : block_kernel_compatibility (a i).d (a' i).d z B) (y) (y') :
    configuration_pairing a a' i B z (exists_map_of_aeval_eq_zero_iff a i y) (exists_map_of_aeval_eq_zero_iff a' i y') = B y y' := by
  have h : ∃ p : _ × _, IncreasingRelationPath a i z (exists_map_of_aeval_eq_zero_iff a i y) p.1 ∧ IncreasingRelationPath a' i z (exists_map_of_aeval_eq_zero_iff a' i y') p.2 :=
    ⟨(y, y'), fun l _ => initial_term_some y l, fun l _ => initial_term_some y' l⟩
  rw [increasing_path_product, exists_independent_subfamily_span_eq, dif_pos h]
  exact hB _ _ _ _
    (fun l hl => Option.some_injective _ ((h.choose_spec.1 l hl).symm.trans (initial_term_some y l)))
    fun l hl => Option.some_injective _ ((h.choose_spec.2 l hl).symm.trans (initial_term_some y' l))

private theorem exists_value_of_nonzero_entry {x} {y'} (h : configuration_pairing a a' i B z x (exists_map_of_aeval_eq_zero_iff a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  rw [increasing_path_product, exists_independent_subfamily_span_eq] at h
  split_ifs at h with hp
  · exact ⟨_, hp.choose_spec.1 l hl⟩
  · exact absurd rfl h
end factor

theorem block_reduction_and_atlas {a a' : ι → Moc_101 A} (h : ∀ i, (a i).ReductionAndAtlasHypotheses (a' i)) : (eval_sum_elim_eq_algebra_map_mul a).ReductionAndAtlasHypotheses (eval_sum_elim_eq_algebra_map_mul a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp id fun ⟨l', h'⟩ => ⟨some ⟨i, l'⟩, h'⟩

theorem block_local_compatibility {a a' : ι → Moc_101 A} (ho : ∀ i, (a i).ReductionAndAtlasHypotheses (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (eval_sum_elim_eq_algebra_map_mul a).Loc (eval_sum_elim_eq_algebra_map_mul a') := by
  classical
  choose K hK hT hw using h
  let Z i := insert 0 (univ.image (a' i).d)
  have int_109 : ∀ i l, (a i).d l ∈ Z i := fun i l =>
    mem_insert.2 ((ho i l).imp id fun ⟨l', h⟩ => mem_image.2 ⟨l', mem_univ _, h⟩)
  choose B hB h_le_6544 using fun i => exists_compatible_block_kernel (hK i) (Z i) (mem_insert_self 0 _) (int_109 i)
    fun l => mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  let L (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) (x' : ∀ o, (eval_sum_elim_eq_algebra_map_mul a').X o) :=
    exists_bounded_eliminant_of_invariant_family (x none = x' none) * ∏ i, ∏ z ∈ Z i, configuration_pairing a a' i (B i z) z x x'
  have hE : ∀ i y y', L (exists_map_of_aeval_eq_zero_iff a i y) (exists_map_of_aeval_eq_zero_iff a' i y') = K i y y' := fun i y y' => by
    have h0 : exists_map_of_aeval_eq_zero_iff a i y none = exists_map_of_aeval_eq_zero_iff a' i y' none := rfl
    dsimp only [L]
    rw [h_le_6544, indicator_of_true h0, one_mul,
      prod_eq_single i (fun j _ hj => prod_eq_one fun z hz => ?_) (by simp)]
    · exact prod_congr rfl fun z _ => block_initial_term_apply (hB i z) y y'
    · rw [block_eliminant_embedding hj
          ((mem_insert.1 hz).imp id fun h => (mem_image.1 h).imp fun _ h => h.2),
        indicator_of_true (show block_coordinate_condition a j z (exists_map_of_aeval_eq_zero_iff a i y) from fun l _ => tagged_coordinates_ne_zero y hj l)]
  have hL : ∀ i x y', L x (exists_map_of_aeval_eq_zero_iff a' i y') ≠ 0 → ∃ y, x = exists_map_of_aeval_eq_zero_iff a i y := fun i x y' hx => by
    simp only [L, mul_ne_zero_iff, prod_ne_zero_iff, indicator_ne_zero_iff] at hx
    choose y hy using fun l => exists_value_of_nonzero_entry (hx.2 i (mem_univ i) _ (int_109 i l)) rfl
    refine ⟨y, (configuration_domain_iff y).2 ⟨hx.1, fun j l hj => ?_, hy⟩⟩
    have := hx.2 j (mem_univ j) _ (int_109 j l)
    rw [block_eliminant_embedding hj (ho j l)] at this
    exact indicator_ne_zero_iff.1 this l rfl
  refine Loc.transfer_of_finite_expansion (P := fun ω => ∀ l, (a' ω.1).X l) (fun ω => exists_map_of_aeval_eq_zero_iff a' ω.1)
    (fun ω => (a' ω.1).T ω.2) (transfer_sum_apply a') (K := L)
    (block_function_mul_mem (block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := 0) ?_) (block_function_prod_mem _ fun i _ => block_function_prod_mem _ fun z _ =>
      (block_degree_compatibility (B := B i z)).pow_mul_mem_of_span_mul_le)) ?_ ?_
  · intro x₁ x₂ x₁' x₂' h h'
    dsimp only
    rw [h none rfl, h' none rfl]
  · rintro ⟨i, ω⟩ x
    by_cases hx : ∃ y, x = exists_map_of_aeval_eq_zero_iff a i y
    · obtain ⟨y, rfl⟩ := hx
      rw [block_tensor_apply_embedding, hT i ω y]
      exact sum_congr rfl fun y' _ => by rw [hE]
    · rw [show (eval_sum_elim_eq_algebra_map_mul a).T (i, ω) x = 0 from by_contra fun h0 => hx (exists_embedding_of_subset h0)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hL i x y') hx), zero_mul]).symm
  · rintro ⟨i, ω⟩ x y' hc hx
    obtain ⟨y, rfl⟩ := hL i x y' hx
    exact (norm_initial_eq y).trans_le ((hw i ω y y' hc ((hE i y y').symm ▸ hx)).trans (norm_initial_eq y').ge)

theorem labelled_configuration_congr {a a' : ι → Moc_101 A} (h : ∀ i, (a i).labelled_configuration_relation (a' i)) : (eval_sum_elim_eq_algebra_map_mul a).labelled_configuration_relation (eval_sum_elim_eq_algebra_map_mul a') := by
  exact (refl_trans_gen_pi (fun _ => SiegelGeneratorStep.exists_root_reflection_matrix) h).lift eval_sum_elim_eq_algebra_map_mul fun _ _ hs => generator_step_iff.2
    ⟨block_reduction_and_atlas fun i => (generator_step_iff.1 (hs i)).1,
      block_local_compatibility (fun i => (generator_step_iff.1 (hs i)).1) fun i => (generator_step_iff.1 (hs i)).2⟩

end Ari_102.FiniteConfigurations.Moc_101
