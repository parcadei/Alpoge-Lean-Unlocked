module

public import P.DyadicValuationEq_M62067

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
open Moc_101
variable {A B ι : Type} [Fintype ι] {c : ι → Moc_101 A} {e : Moc_101 (ι × A)}

theorem indexed_family_norm_comparison (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, exists_bounded_eliminant_of_invariant_family (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, e.norm_sum_le_homogeneous_card (n i y) ≤ (c i).norm_sum_le_homogeneous_card y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (block_diagonal_adjoint : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, block_diagonal_adjoint l i = block_diagonal_adjoint l j)
    (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = block_diagonal_adjoint l i) :
    e.Loc (eval_sum_elim_eq_algebra_map_mul c) := by
  refine Loc.transfer_coordinate_weight_bound n hT hw (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = block_diagonal_adjoint l (x' none))
    (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun i y x => ⟨fun H => funext fun l => ?_, ?_⟩
  · rcases j with q | l
    · simp only [Sum.elim_inl, h (g q) rfl, h' (some q) (hd q).symm]
    · have eq (q) (hq : g q = l) := h' (some q) ((hd q).symm.trans (congrArg e.d hq))
      have antilinear_part_eq := (hbl l).elim (fun h0 => congrArg (block_diagonal_adjoint l) (h' none h0.symm)) fun hc => hc _ _
      simp only [Sum.elim_inr, h l rfl, antilinear_part_eq]
      exact propext (imp_congr (forall₂_congr fun q hq => by rw [eq q hq]) Iff.rfl)
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (H (.inl ⟨i, l'⟩) (y l') (initial_term_some y l')).trans (hr i y l').symm
    · push_neg at hl
      exact (H (.inr l) fun ⟨j, l'⟩ hq =>
        tagged_coordinates_ne_zero y (fun hj => by subst hj; exact hl l' hq) l').trans (hn i y l hl).symm
  · rintro rfl (⟨j, l⟩ | l)
    · intro v wed_100
      by_cases hj : j = i
      · subst hj
        obtain rfl := Option.some.inj ((initial_term_some y l).symm.trans wed_100)
        exact hr _ y l
      · simp [tagged_coordinates_ne_zero y hj l] at wed_100
    · exact fun H => hn i y l fun l' hl' =>
        Option.some_ne_none _ ((initial_term_some y l').symm.trans (H _ hl'))

theorem coordinate_factorization_bound (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, exists_bounded_eliminant_of_invariant_family (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).norm_sum_le_homogeneous_card y ≤ e.norm_sum_le_homogeneous_card (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (eval_sum_elim_eq_algebra_map_mul c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (eval_sum_elim_eq_algebra_map_mul c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = exists_map_of_aeval_eq_zero_iff c i y) : (eval_sum_elim_eq_algebra_map_mul c).Loc e := by
  refine Loc.transfer_of_finite_expansion (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (block_kernel_compatible_forall (eval_sum_elim_eq_algebra_map_mul c).d (fun o x x' => x o = φ x' o) (fun o x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hn, transfer_sum_apply]) fun ω x y _ h => ?_
  · simp only [h o rfl, hφ o x₁' x₂' h']
  · obtain rfl := (indicator_ne_zero_iff.1 h).trans (hn _ _)
    exact (norm_initial_eq y).trans_le (hw _ y)

theorem dependent_sum_norm_comparison (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, exists_bounded_eliminant_of_invariant_family (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).norm_sum_le_homogeneous_card y ≤ e.norm_sum_le_homogeneous_card (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (eval_sum_elim_eq_algebra_map_mul c).Loc (e.scaled_pair_sum id Prod.fst e.d) := by
  classical
  let m (i) (y : ∀ l, (c i).X l) : ∀ l, (e.scaled_pair_sum id Prod.fst e.d).X l := Sum.rec (n i y) fun _ => i
  refine coordinate_factorization_bound m (fun ω x => ?_)
    (fun i y => (hw i y).trans_eq (extended_norm_restrict _ _ _ _ (m i y)).symm)
    (fun x => Option.rec (x (.inr l₀)) fun q =>
      if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    (fun o x x' h => ?_) fun i y => (configuration_domain_iff _).2
      ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans
      (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((indicator_and _ _).symm.trans
      (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rcases o with _ | q
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none)
        (h (.inr (g q)) (hd q)) (h (.inl (g q)) (hd q))

theorem locality_of_support_index (idx : (∀ l, e.X l) → ι)
    (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.scaled_pair_sum id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.block_function_transfer (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => exists_bounded_eliminant_of_invariant_family (x (.inr ()) = idx fun l => x (.inl l)))
    (block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := 0) fun x₁ x₂ _ _ h _ => by
      simp only [h (.inr ()) rfl, hi _ _ fun l => h (.inl l)])
    (fun ω x => ?_) fun _ x _ => (extended_norm_restrict _ _ _ _ x).le
  show _ * e.T ω _ = _
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · rw [h0, mul_zero, mul_zero]
  · exact congrArg (· * _) (congrArg exists_bounded_eliminant_of_invariant_family (propext
      ⟨fun H => (H ()).trans (h ω _ h0).symm, fun H _ => H.trans (h ω _ h0)⟩))

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → Moc_101 A) (a' : ι' → Moc_101 B)

def prod_local_transfer : Moc_101 ((ι × ι') × A × B) :=
  ((eval_sum_elim_eq_algebra_map_mul a).mul (eval_sum_elim_eq_algebra_map_mul a')).exi_108 fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def product_family_section (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) :
    ∀ l, (prod_local_transfer a a').X l :=
  Sum.rec (exists_map_of_aeval_eq_zero_iff a p.1 fun l => y (.inl l)) (exists_map_of_aeval_eq_zero_iff a' p.2 fun l => y (.inr l))

private def product_local_index : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (prod_local_transfer a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem product_transfer_kernel_sum (ω x) : (prod_local_transfer a a').T ω x =
    ∑ y, exists_bounded_eliminant_of_invariant_family (x = product_family_section a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (transfer_sum_apply ..) (transfer_sum_apply ..)).trans
    ((sum_pi_sum_type_mul (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans
      (sum_congr rfl fun y _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)))
  refine (indicator_and _ _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext
    ⟨fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2)), ?_⟩))
  rintro rfl
  exact ⟨rfl, rfl⟩

private theorem product_transfer_preserves_norm (p y) :
    (prod_local_transfer a a').norm_sum_le_homogeneous_card (product_family_section a a' p y) = ((a p.1).mul (a' p.2)).norm_sum_le_homogeneous_card y :=
  (Moc_101.product_family_value (eval_sum_elim_eq_algebra_map_mul a) (eval_sum_elim_eq_algebra_map_mul a') _).trans ((congrArg₂ (· + ·) (norm_initial_eq _) (norm_initial_eq _)).trans
    (Moc_101.product_family_value _ _ y).symm)

private theorem product_transfer_preserves_degree (q) :
    (prod_local_transfer a a').d (product_local_index a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem prod_transfer_local_relation : (prod_local_transfer a a').Loc (eval_sum_elim_eq_algebra_map_mul fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine indexed_family_norm_comparison (product_family_section a a') (product_transfer_kernel_sum a a') (fun p y => (product_transfer_preserves_norm a a' p y).le)
    (product_local_index a a') (product_transfer_preserves_degree a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => some v | ⟨_, .inr _⟩, v => some v)
    (fun i y l => by rcases l with l | l <;> exact initial_term_some _ l)
    (fun l i => match l with
      | .inl none => i.1 | .inr none => i.2 | .inl (some _) => none | .inr (some _) => none)
    (fun l => match l with
      | .inl none | .inr none => .inl rfl
      | .inl (some _) | .inr (some _) => .inr fun _ _ => rfl) fun i y l h => ?_
  rcases l with (_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)
  exacts [rfl, tagged_coordinates_ne_zero _ (fun hj => by subst hj; exact h (.inl l) rfl) l, rfl,
    tagged_coordinates_ne_zero _ (fun hj => by subst hj; exact h (.inr l) rfl) l]

theorem product_locality_scaled : (eval_sum_elim_eq_algebra_map_mul fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((prod_local_transfer a a').scaled_pair_sum id Prod.fst (prod_local_transfer a a').d) := by
  refine dependent_sum_norm_comparison (product_family_section a a') (product_transfer_kernel_sum a a') (fun p y => (product_transfer_preserves_norm a a' p y).ge)
    (product_local_index a a') (product_transfer_preserves_degree a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => v | ⟨_, .inr _⟩, v => v)
    (fun i y l => by rcases l with l | l <;> exact initial_term_some _ l) (l₀ := .inl none) rfl

theorem product_locality_zero :
    ((prod_local_transfer a a').scaled_pair_sum id Prod.fst fun _ : Unit => 0).Loc (prod_local_transfer a a') :=
  locality_of_support_index (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ hx => Prod.ext
      (congrFun (exists_embedding_of_subset (left_ne_zero_of_mul hx)).choose_spec none)
      (congrFun (exists_embedding_of_subset (right_ne_zero_of_mul hx)).choose_spec none)
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → Moc_101 A)

def product_valuation_transfer (P : Type) [Fintype P] : Moc_101 ((P → ι) × (P → A)) :=
  (Moc_101.wei_100 fun _ : P => eval_sum_elim_eq_algebra_map_mul a).exi_108 fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def reindex_product_coordinates (f : P → ι) (y : ∀ l, (Moc_101.wei_100 fun p => a (f p)).X l) : ∀ l, (product_valuation_transfer a P).X l :=
  fun l => exists_map_of_aeval_eq_zero_iff a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem weighted_product_entry (ω : (P → ι) × (P → A)) (x) : (product_valuation_transfer a P).T ω x =
    ∑ y, exists_bounded_eliminant_of_invariant_family (x = reindex_product_coordinates a ω.1 y) * (Moc_101.wei_100 fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => transfer_sum_apply a _ _).trans ((Fintype.prod_sum _).trans
    (Fintype.sum_equiv (Equiv.piCurry _).symm _ _ fun Y => ?_))
  refine prod_mul_distrib.trans (congrArg (· * _) ((forall_indicator_eq_prod _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family
    (propext ⟨fun H => funext fun l => congrFun (H l.1) l.2, ?_⟩))))
  rintro rfl p
  rfl

omit [DecidableEq P] in
private theorem weighted_product_norm (f : P → ι) (y) :
    (product_valuation_transfer a P).norm_sum_le_homogeneous_card (reindex_product_coordinates a f y) = (Moc_101.wei_100 fun p => a (f p)).norm_sum_le_homogeneous_card y :=
  (Moc_101.product_norm_sum (fun _ : P => eval_sum_elim_eq_algebra_map_mul a) (reindex_product_coordinates a f y)).trans
    ((sum_congr rfl fun p _ => norm_initial_eq fun l => y ⟨p, l⟩).trans (Moc_101.product_norm_sum _ y).symm)

theorem coordinate_product_transfer : (product_valuation_transfer a P).Loc (eval_sum_elim_eq_algebra_map_mul fun f : P → ι => Moc_101.wei_100 fun p => a (f p)) := by
  refine indexed_family_norm_comparison (reindex_product_coordinates a) (weighted_product_entry a) (fun f y => (weighted_product_norm a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ v => some v)
    (fun _ _ l => initial_term_some _ l.2)
    (fun l f => match l with | ⟨p, none⟩ => f p | ⟨_, some _⟩ => none)
    (fun l => match l with | ⟨_, none⟩ => .inl rfl | ⟨_, some _⟩ => .inr fun _ _ => rfl)
    fun f y l h => ?_
  rcases l with ⟨p, _ | ⟨j, l⟩⟩
  exacts [rfl, tagged_coordinates_ne_zero _ (fun (hj : j = f p) => by subst hj; exact h ⟨p, l⟩ rfl) l]
end pi

end Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
