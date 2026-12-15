module

public import P.ExistsBoundAfterMatrixMap_M40621

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.Moc_101
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def exists_map_of_aeval_eq_zero_iff (a : ι → Moc_101 A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → Moc_101 A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem initial_term_some (l) : exists_map_of_aeval_eq_zero_iff a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem tagged_coordinates_ne_zero (h : j ≠ i) (l) : exists_map_of_aeval_eq_zero_iff a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem configuration_domain_iff {z : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o} : z = exists_map_of_aeval_eq_zero_iff a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => tagged_coordinates_ne_zero y h l, initial_term_some y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (initial_term_some y l).symm
      · exact (h₁ j l h).trans (tagged_coordinates_ne_zero y h l).symm

theorem initial_term_embedding_injective : Function.Injective (exists_map_of_aeval_eq_zero_iff a i) := fun y y' h => funext fun l =>
  Option.some.inj ((initial_term_some y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (initial_term_some y' l)))

theorem norm_initial_eq : (eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card (exists_map_of_aeval_eq_zero_iff a i y) = (a i).norm_sum_le_homogeneous_card y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (eval_sum_elim_eq_algebra_map_mul a).wt (some p) (exists_map_of_aeval_eq_zero_iff a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [tagged_coordinates_ne_zero y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [initial_term_some y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (eval_sum_elim_eq_algebra_map_mul a).wt o (exists_map_of_aeval_eq_zero_iff a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem transfer_sum_apply (a : ι → Moc_101 A) (ω : ι × A) (z) :
    (eval_sum_elim_eq_algebra_map_mul a).T ω z = ∑ y, exists_bounded_eliminant_of_invariant_family (z = exists_map_of_aeval_eq_zero_iff a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (ite_eq_indicator_mul _).trans ((congrArg _ ((ite_eq_indicator_mul _).trans
    (congrArg _ (sum_congr rfl fun _ _ => ite_eq_indicator_mul _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [configuration_domain_iff, indicator_and, mul_assoc]
  rfl

theorem block_tensor_apply_embedding (a : ι → Moc_101 A) (i : ι) (ω : A) (y) : (eval_sum_elim_eq_algebra_map_mul a).T (i, ω) (exists_map_of_aeval_eq_zero_iff a i y) = (a i).T ω y := by
  simp only [transfer_sum_apply, initial_term_embedding_injective.eq_iff, sum_indicator_mul_eq]

theorem exists_embedding_of_subset {a : ι → Moc_101 A} {ω : ι × A} {z} (h : (eval_sum_elim_eq_algebra_map_mul a).T ω z ≠ 0) : ∃ y, z = exists_map_of_aeval_eq_zero_iff a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (transfer_sum_apply a ω z ▸ h)
  exact ⟨y, indicator_ne_zero_iff.1 (left_ne_zero_of_mul hy)⟩

theorem configuration_zero_of_label_ne {a : ι → Moc_101 A} {ω : ι × A} {z : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o} (h : z none ≠ ω.1) : (eval_sum_elim_eq_algebra_map_mul a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := exists_embedding_of_subset h'; h (hy ▸ rfl)

theorem sum_eq_fiber_sum [Fintype A] (a : ι → Moc_101 A) (f : ι × A → ℚ) (z : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) :
    ∑ α, f α * (eval_sum_elim_eq_algebra_map_mul a).T α z = ∑ ω, f (z none, ω) * (eval_sum_elim_eq_algebra_map_mul a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [configuration_zero_of_label_ne hi.symm, mul_zero]

theorem coordinate_block_mem (a : ι → Moc_101 A) (i : ι) :
    (fun z y => exists_bounded_eliminant_of_invariant_family (z = exists_map_of_aeval_eq_zero_iff a i y)) ∈ block_function_submonoid (eval_sum_elim_eq_algebra_map_mul a).X (a i).X (eval_sum_elim_eq_algebra_map_mul a).d (a i).d := by
  refine block_kernel_compatible_forall (eval_sum_elim_eq_algebra_map_mul a).d (fun o z y => z o = exists_map_of_aeval_eq_zero_iff a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e : exists_map_of_aeval_eq_zero_iff a i y o = exists_map_of_aeval_eq_zero_iff a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [initial_term_some, initial_term_some, h' l rfl]
      · rw [tagged_coordinates_ne_zero y hj, tagged_coordinates_ne_zero y' hj]
  simp only [e, h o rfl]

theorem product_local_component (a : ι → Moc_101 A) (i : ι) : ((eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.mk i)).Loc (a i) :=
  ⟨_, coordinate_block_mem a i, fun ω z => transfer_sum_apply a (i, ω) z, fun _ _ y _ h => (indicator_ne_zero_iff.1 h).symm ▸ (norm_initial_eq y).le⟩

theorem block_restriction_local (a : ι → Moc_101 A) (i : ι) : (a i).Loc ((eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.mk i)) := by
  refine Loc.transfer_of_finite_expansion (fun _ => exists_map_of_aeval_eq_zero_iff a i) (a i).T (fun ω z => transfer_sum_apply a (i, ω) z) (transpose_mem_block_submonoid (coordinate_block_mem a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [initial_term_embedding_injective.eq_iff, sum_indicator_eq]
  · obtain rfl : y' = y := initial_term_embedding_injective (indicator_ne_zero_iff.1 h)
    exact (norm_initial_eq y').ge

theorem Loc.transfer_coordinate_weight_bound {a : ι → Moc_101 A} {e : Moc_101 (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, exists_bounded_eliminant_of_invariant_family (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.norm_sum_le_homogeneous_card (n i y) ≤ (a i).norm_sum_le_homogeneous_card y)
    {J : Type} [Finite J] (z : J → double_block_equiv) (R : J → (∀ l, e.X l) → (∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) → Prop)
    (hR : ∀ j, block_kernel_compatibility e.d (eval_sum_elim_eq_algebra_map_mul a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (exists_map_of_aeval_eq_zero_iff a i y)) ↔ x = n i y) :
    e.Loc (eval_sum_elim_eq_algebra_map_mul a) := by
  refine Loc.transfer_of_finite_expansion (fun ω => exists_map_of_aeval_eq_zero_iff a ω.1) (fun ω => (a ω.1).T ω.2) (transfer_sum_apply a) (block_kernel_compatible_forall z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (indicator_ne_zero_iff.1 hx)
  exact (hw _ y).trans (norm_initial_eq y).ge

theorem product_local_reindex (a : ι → Moc_101 A) (g : P → ι) : ((eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.map g id)).Loc (eval_sum_elim_eq_algebra_map_mul fun p => a (g p)) := by
  refine Loc.transfer_coordinate_weight_bound (fun p => exists_map_of_aeval_eq_zero_iff a (g p)) (fun ω => transfer_sum_apply a _) (fun _ y => (norm_initial_eq y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (configuration_domain_iff y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, eva_108⟩
    refine eva_108 (tagged_coordinates_ne_zero (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := initial_term_some (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((initial_term_some y l).trans (initial_term_some (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (tagged_coordinates_ne_zero (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (initial_term_some (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (tagged_coordinates_ne_zero y hj l)

open Classical in
private def exists_independent_subfamily_span_eq {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def local_coordinate_transfer_condition (a : ι → Moc_101 A) (i : ι) (z : double_block_equiv) (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def IncreasingRelationPath (a : ι → Moc_101 A) (i : ι) (z : double_block_equiv) (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) (y : ∀ l, (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def block_coordinate_condition (a : ι → Moc_101 A) (i : ι) (z : double_block_equiv) (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def configuration_pairing (a a' : ι → Moc_101 A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : double_block_equiv)
    (x : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) (x' : ∀ o, (eval_sum_elim_eq_algebra_map_mul a').X o) : ℚ :=
  exists_bounded_eliminant_of_invariant_family (local_coordinate_transfer_condition a' i z x') * exists_independent_subfamily_span_eq B (fun p => IncreasingRelationPath a i z x p.1 ∧ IncreasingRelationPath a' i z x' p.2) +
    exists_bounded_eliminant_of_invariant_family (¬local_coordinate_transfer_condition a' i z x') * exists_bounded_eliminant_of_invariant_family (block_coordinate_condition a i z x)

section factor
variable {a a' : ι → Moc_101 A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : double_block_equiv}

private theorem product_coordinate_congr {x₁ x₂ : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o} (h : ∀ o, (eval_sum_elim_eq_algebra_map_mul a).d o = z → x₁ o = x₂ o) :
    local_coordinate_transfer_condition a i z x₁ = local_coordinate_transfer_condition a i z x₂ ∧ IncreasingRelationPath a i z x₁ = IncreasingRelationPath a i z x₂ ∧ block_coordinate_condition a i z x₁ = block_coordinate_condition a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem block_degree_compatibility : block_kernel_compatibility (eval_sum_elim_eq_algebra_map_mul a).d (eval_sum_elim_eq_algebra_map_mul a').d z (configuration_pairing a a' i B z) := fun _ _ _ _ h h' => by
  rw [configuration_pairing, configuration_pairing, (product_coordinate_congr h').1, (product_coordinate_congr h').2.1, (product_coordinate_congr h).2.1,
    (product_coordinate_congr h).2.2]

private theorem block_eliminant_embedding {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    configuration_pairing a a' i B z x (exists_map_of_aeval_eq_zero_iff a' j y') = exists_bounded_eliminant_of_invariant_family (block_coordinate_condition a i z x) := by
  have h : ¬local_coordinate_transfer_condition a' i z (exists_map_of_aeval_eq_zero_iff a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (tagged_coordinates_ne_zero y' hj l)
  rw [configuration_pairing, indicator_of_not h, indicator_of_true h, zero_mul, zero_add, one_mul]

private theorem increasing_path_product (x) (y' : ∀ l, (a' i).X l) : configuration_pairing a a' i B z x (exists_map_of_aeval_eq_zero_iff a' i y') =
    exists_independent_subfamily_span_eq B fun p => IncreasingRelationPath a i z x p.1 ∧ IncreasingRelationPath a' i z (exists_map_of_aeval_eq_zero_iff a' i y') p.2 := by
  have h : local_coordinate_transfer_condition a' i z (exists_map_of_aeval_eq_zero_iff a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (initial_term_some y' l).symm.trans e⟩
  rw [configuration_pairing, indicator_of_true h, indicator_of_not (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem block_initial_term_apply (hB : block_kernel_compatibility (a i).d (a' i).d z B) (y) (y') :
    configuration_pairing a a' i B z (exists_map_of_aeval_eq_zero_iff a i y) (exists_map_of_aeval_eq_zero_iff a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, IncreasingRelationPath a i z (exists_map_of_aeval_eq_zero_iff a i y) p.1 ∧ IncreasingRelationPath a' i z (exists_map_of_aeval_eq_zero_iff a' i y') p.2 :=
    ⟨(y, y'), fun l _ => initial_term_some y l, fun l _ => initial_term_some y' l⟩
  refine (increasing_path_product _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (initial_term_some y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (initial_term_some y' l))

private theorem exists_value_of_nonzero_entry {x} {y'} (h : configuration_pairing a a' i B z x (exists_map_of_aeval_eq_zero_iff a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((increasing_path_product x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem block_reduction_and_atlas {a a' : ι → Moc_101 A} (h : ∀ i, (a i).ReductionAndAtlasHypotheses (a' i)) : (eval_sum_elim_eq_algebra_map_mul a).ReductionAndAtlasHypotheses (eval_sum_elim_eq_algebra_map_mul a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem block_local_compatibility {a a' : ι → Moc_101 A} (ho : ∀ i, (a i).ReductionAndAtlasHypotheses (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (eval_sum_elim_eq_algebra_map_mul a).Loc (eval_sum_elim_eq_algebra_map_mul a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset double_block_equiv := fun i => insert 0 (univ.image (a' i).d)
  have int_109 (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB h_le_6544 using fun i => exists_compatible_block_kernel (hK i) (Z i) ((int_109 i 0).2 (Or.inl rfl)) (fun l => (int_109 i _).2 (ho i l))
    fun l => (int_109 i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (eval_sum_elim_eq_algebra_map_mul a).X o) → (∀ o, (eval_sum_elim_eq_algebra_map_mul a').X o) → ℚ := fun x x' =>
    exists_bounded_eliminant_of_invariant_family ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, configuration_pairing a a' i (B i z) z x x'
  have hL : L ∈ block_function_submonoid (eval_sum_elim_eq_algebra_map_mul a).X (eval_sum_elim_eq_algebra_map_mul a').X (eval_sum_elim_eq_algebra_map_mul a).d (eval_sum_elim_eq_algebra_map_mul a').d :=
    block_function_mul_mem (block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (block_function_prod_mem _ fun i _ => block_function_prod_mem _ fun z _ => block_degree_compatibility.pow_mul_mem_of_span_mul_le)
  have h_loc_6245 (i y y') : L (exists_map_of_aeval_eq_zero_iff a i y) (exists_map_of_aeval_eq_zero_iff a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (indicator_of_true rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (block_eliminant_embedding hj ((int_109 j z).1 hz) _ _).trans (indicator_of_true fun l _ => tagged_coordinates_ne_zero y hj l)
    · rw [one_mul, h_le_6544]
      exact prod_congr rfl fun z _ => block_initial_term_apply (hB i z) y y'
  have hsupp (i x y') (h : L x (exists_map_of_aeval_eq_zero_iff a' i y') ≠ 0) : ∃ y, x = exists_map_of_aeval_eq_zero_iff a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((int_109 j _).2 (ho j l))
    choose y hy using fun l => exists_value_of_nonzero_entry (hf i l) rfl
    refine ⟨y, (configuration_domain_iff y).2 ⟨indicator_ne_zero_iff.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact indicator_ne_zero_iff.1 ((block_eliminant_embedding hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.transfer_of_finite_expansion (fun ω => exists_map_of_aeval_eq_zero_iff a' ω.1) (fun ω => (a' ω.1).T ω.2) (transfer_sum_apply a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = exists_map_of_aeval_eq_zero_iff a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [h_loc_6245, ← hT]
      exact block_tensor_apply_embedding a ω.1 ω.2 y
    · rw [not_not.1 (mt exists_embedding_of_subset hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [norm_initial_eq, norm_initial_eq]
    exact hw _ _ y y' h (h_loc_6245 _ y y' ▸ h')

theorem labelled_configuration_congr {a a' : ι → Moc_101 A} (h : ∀ i, (a i).labelled_configuration_relation (a' i)) : (eval_sum_elim_eq_algebra_map_mul a).labelled_configuration_relation (eval_sum_elim_eq_algebra_map_mul a') :=
  Relation.ReflTransGen.lift eval_sum_elim_eq_algebra_map_mul (fun _ _ h => generator_step_iff.2 ⟨block_reduction_and_atlas fun i => (generator_step_iff.1 (h i)).1,
    block_local_compatibility (fun i => (generator_step_iff.1 (h i)).1) fun i => (generator_step_iff.1 (h i)).2⟩) _ _
    (refl_trans_gen_pi (r := fun _ => SiegelGeneratorStep) (fun _ => SiegelGeneratorStep.exists_root_reflection_matrix) h)

end Ari_102.FiniteConfigurations.Moc_101
