module

public import P.DyadicValuationEq_M62067

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
open Moc_101
variable {A B ι : Type} [Fintype ι] {c : ι → Moc_101 A} {e : Moc_101 (ι × A)}

theorem indexed_family_norm_comparison (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, exists_bounded_eliminant_of_invariant_family (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, e.norm_sum_le_homogeneous_card (n i y) ≤ (c i).norm_sum_le_homogeneous_card y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (block_diagonal_adjoint : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, block_diagonal_adjoint l i = block_diagonal_adjoint l j) (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = block_diagonal_adjoint l i) :
    e.Loc (eval_sum_elim_eq_algebra_map_mul c) := by
  refine Loc.transfer_coordinate_weight_bound n hT hw (J := (Σ i, (c i).L) ⊕ e.L) (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = block_diagonal_adjoint l (x' none)) ?_
    fun i y x => ⟨fun h => funext fun l => ?_, ?_⟩
  · rintro (q | l) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ (fun (a : e.X (g q)) (o : Option _) => ∀ v, o = some v → a = r q v) (h (g q) rfl)
        (h' (some q) (hd q).symm)
    · refine congrArg₂ (· → ·) (forall_congr fun q => propext (imp_congr_right fun hq => ?_))
        (congrArg₂ (· = ·) (h l rfl) ?_)
      · rw [h' (some q) ((hd q).symm.trans (congrArg e.d hq))]
      · exact (hbl l).elim (fun h0 => congrArg (block_diagonal_adjoint l) (h' none h0.symm)) fun hb => hb _ _
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (h (.inl ⟨i, l'⟩) _ (initial_term_some y l')).trans (hr i y l').symm
    · refine (h (.inr l) fun ⟨j, l'⟩ hq => tagged_coordinates_ne_zero y ?_ l').trans (hn i y l (not_exists.1 hl)).symm
      rintro rfl
      exact hl ⟨l', hq⟩
  · rintro rfl (⟨j, l⟩ | l)
    · intro v wed_100
      by_cases hj : j = i
      · subst hj
        obtain rfl : y l = v := Option.some.inj ((initial_term_some y l).symm.trans wed_100)
        exact hr j y l
      · cases (tagged_coordinates_ne_zero y hj l).symm.trans wed_100
    · intro h
      exact hn i y l fun l' hl => by cases (initial_term_some y l').symm.trans (h ⟨i, l'⟩ hl)

theorem coordinate_factorization_bound (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, exists_bounded_eliminant_of_invariant_family (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).norm_sum_le_homogeneous_card y ≤ e.norm_sum_le_homogeneous_card (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (eval_sum_elim_eq_algebra_map_mul c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (eval_sum_elim_eq_algebra_map_mul c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = exists_map_of_aeval_eq_zero_iff c i y) : (eval_sum_elim_eq_algebra_map_mul c).Loc e := by
  refine Loc.transfer_of_finite_expansion (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (block_kernel_compatible_forall (eval_sum_elim_eq_algebra_map_mul c).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_) fun _ _ => funext_iff)
    (fun ω x => by simp only [hn, transfer_sum_apply]) fun ω x y _ h => ?_
  · simp only [hφ o x x' h', h o rfl]
  · obtain rfl := (indicator_ne_zero_iff.1 h).trans (hn _ _)
    exact (norm_initial_eq y).trans_le (hw _ y)

theorem dependent_sum_norm_comparison (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, exists_bounded_eliminant_of_invariant_family (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).norm_sum_le_homogeneous_card y ≤ e.norm_sum_le_homogeneous_card (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (eval_sum_elim_eq_algebra_map_mul c).Loc (e.scaled_pair_sum id Prod.fst e.d) := by
  classical
  refine coordinate_factorization_bound (e := e.scaled_pair_sum id Prod.fst e.d) (fun i y => Sum.rec (n i y) fun _ => i) (fun ω x => ?_)
    (fun i y => (hw i y).trans (extended_norm_restrict e id Prod.fst e.d (Sum.rec (n i y) fun _ => i)).ge)
    (fun x => Option.rec (x (.inr l₀)) fun q => if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    ?_ fun i y => (configuration_domain_iff _).2 ⟨rfl, fun j l hj => ite_eq_right hj.symm,
      fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((indicator_and _ _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rintro (_ | q) x x' h
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none) (h (.inr (g q)) (hd q))
        (h (.inl (g q)) (hd q))

theorem locality_of_support_index (idx : (∀ l, e.X l) → ι) (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.scaled_pair_sum id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.block_function_transfer (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => exists_bounded_eliminant_of_invariant_family (x (.inr ()) = idx fun l => x (.inl l)))
    (block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, hi _ _ fun l hl => h (.inl l) hl])
    (fun ω x => ?_) fun _ x _ => (extended_norm_restrict e id Prod.fst (fun _ : Unit => 0) x).le
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  · rw [h _ _ h0]
    exact congrArg (exists_bounded_eliminant_of_invariant_family · * _) (propext Unique.forall_iff)

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → Moc_101 A) (a' : ι' → Moc_101 B)

def prod_local_transfer : Moc_101 ((ι × ι') × A × B) :=
  ((eval_sum_elim_eq_algebra_map_mul a).mul (eval_sum_elim_eq_algebra_map_mul a')).exi_108 fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def product_family_section (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) : ∀ l, (prod_local_transfer a a').X l :=
  Sum.rec (exists_map_of_aeval_eq_zero_iff a p.1 fun l => y (.inl l)) (exists_map_of_aeval_eq_zero_iff a' p.2 fun l => y (.inr l))

private def product_local_index : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (prod_local_transfer a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem product_transfer_kernel_sum (ω x) : (prod_local_transfer a a').T ω x =
    ∑ y, exists_bounded_eliminant_of_invariant_family (x = product_family_section a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (transfer_sum_apply ..) (transfer_sum_apply ..)).trans
    ((sum_pi_sum_type_mul (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
  refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((indicator_and ..).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem product_transfer_preserves_norm (p y) : (prod_local_transfer a a').norm_sum_le_homogeneous_card (product_family_section a a' p y) = ((a p.1).mul (a' p.2)).norm_sum_le_homogeneous_card y :=
  (product_family_value (eval_sum_elim_eq_algebra_map_mul a) (eval_sum_elim_eq_algebra_map_mul a') _).trans ((congrArg₂ (· + ·) (norm_initial_eq _) (norm_initial_eq _)).trans (product_family_value ..).symm)

private theorem product_transfer_preserves_degree (q) : (prod_local_transfer a a').d (product_local_index a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem prod_transfer_local_relation : (prod_local_transfer a a').Loc (eval_sum_elim_eq_algebra_map_mul fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine indexed_family_norm_comparison (product_family_section a a') (product_transfer_kernel_sum a a') (fun p y => (product_transfer_preserves_norm a a' p y).le) (product_local_index a a')
    (product_transfer_preserves_degree a a') (fun | ⟨_, .inl _⟩ => some | ⟨_, .inr _⟩ => some) ?_
    (fun | .inl none => Prod.fst | .inr none => Prod.snd | .inl (some _) => fun _ => none
         | .inr (some _) => fun _ => none) ?_ ?_
  · rintro p y (l | l)
    exacts [initial_term_some _ l, initial_term_some _ l]
  · rintro ((_ | q) | (_ | q))
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl, Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro ⟨i, i'⟩ y ((_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)) h
    · rfl
    · exact tagged_coordinates_ne_zero _ (by rintro rfl; exact h (.inl l) rfl) l
    · rfl
    · exact tagged_coordinates_ne_zero _ (by rintro rfl; exact h (.inr l) rfl) l

theorem product_locality_scaled : (eval_sum_elim_eq_algebra_map_mul fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((prod_local_transfer a a').scaled_pair_sum id Prod.fst (prod_local_transfer a a').d) := by
  refine dependent_sum_norm_comparison (product_family_section a a') (product_transfer_kernel_sum a a') (fun p y => (product_transfer_preserves_norm a a' p y).ge) (product_local_index a a')
    (product_transfer_preserves_degree a a') (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) ?_ (l₀ := .inl none) rfl
  rintro p y (l | l)
  exacts [initial_term_some _ l, initial_term_some _ l]

theorem product_locality_zero : ((prod_local_transfer a a').scaled_pair_sum id Prod.fst fun _ : Unit => 0).Loc (prod_local_transfer a a') :=
  locality_of_support_index (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ h => Prod.ext
      (not_not.1 fun hx => left_ne_zero_of_mul h (configuration_zero_of_label_ne hx))
      (not_not.1 fun hx => right_ne_zero_of_mul h (configuration_zero_of_label_ne hx))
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
  refine (prod_congr rfl fun p _ => transfer_sum_apply a (ω.1 p, ω.2 p) fun l => x ⟨p, l⟩).trans ((Fintype.prod_sum _).trans ?_)
  refine Eq.symm (Fintype.sum_equiv (M := ℚ) (Equiv.piCurry fun p => (a (ω.1 p)).X) _ _ fun y => ?_)
  refine Eq.symm (prod_mul_distrib.trans (congrArg (· * _) ((forall_indicator_eq_prod _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family ?_))))
  exact propext ⟨fun h => funext fun l => congrFun (h l.1) l.2, fun h p => h ▸ rfl⟩

omit [DecidableEq P] in
private theorem weighted_product_norm (f : P → ι) (y) : (product_valuation_transfer a P).norm_sum_le_homogeneous_card (reindex_product_coordinates a f y) = (Moc_101.wei_100 fun p => a (f p)).norm_sum_le_homogeneous_card y :=
  (product_norm_sum (fun _ : P => eval_sum_elim_eq_algebra_map_mul a) (reindex_product_coordinates a f y)).trans
    ((sum_congr rfl fun p _ => norm_initial_eq fun l' => y ⟨p, l'⟩).trans (product_norm_sum (fun p => a (f p)) y).symm)

theorem coordinate_product_transfer : (product_valuation_transfer a P).Loc (eval_sum_elim_eq_algebra_map_mul fun f : P → ι => Moc_101.wei_100 fun p => a (f p)) := by
  refine indexed_family_norm_comparison (reindex_product_coordinates a) (weighted_product_entry a) (fun f y => (weighted_product_norm a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ => some) (fun f y l => initial_term_some _ l.2)
    (fun | ⟨p, none⟩ => fun f => f p | ⟨_, some _⟩ => fun _ => none) ?_ ?_
  · rintro ⟨p, _ | q⟩
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro f y ⟨p, _ | ⟨j, l⟩⟩ h
    · rfl
    · exact tagged_coordinates_ne_zero _ (fun hj => by obtain rfl : j = f p := hj; exact h ⟨p, l⟩ rfl) l
end pi

end Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
