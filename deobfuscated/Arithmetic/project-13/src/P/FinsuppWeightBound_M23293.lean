module

public import P.TraceSquareRealLe_M49497

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : MonomialParameters} {X A BoundedLieFiltration : Type} [Fintype A] [Fintype BoundedLieFiltration] {f : X → DifferentialHeightData} {f' : X → A → DifferentialHeightData}
  {n : X → A → Bool → ℕ}
lemma masked_coefficient_pair_identity (h : ∀ x, finite_family_count_condition D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) : finite_family_count_condition D i p u m f f' n :=
  fun x => h x ()
lemma finite_condition_specialize (h : finite_family_count_condition D i p u m f f' n) (x : X) :
    finite_family_count_condition D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x := fun _ => h x
lemma count_condition_of_zero (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : finite_family_count_condition D i p u m f f' n :=
  ((finite_family_count_condition.const (f := fun _ : X => 0) (m := m) (fun _ => LieSupportProjector.exists_bounded_local_ideal_expansion) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
lemma family_count_mul (h : finite_family_count_condition D i p u m f f' n) (M : X → DifferentialHeightData) (he : ∀ x, LieSupportProjector 0 i (M x)) (hn : ∀ x, isi_100 D (M x) ≤ 2 ^ m') :
    finite_family_count_condition D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.combine_projector_height_bounds (B := Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
lemma finite_condition_congr_1 (h : finite_family_count_condition D i p u m f f' n) {n' : X → A → Bool → ℕ} (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    finite_family_count_condition D i p u m f f' n' := h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z : f' x a = 0
  exacts [by simp [z], by rw [e x a z]]
lemma filtration_indicator_bound {f' : X → (A → F) → DifferentialHeightData} {g : X → (A → F) → Bool × BoundedLieFiltration → F}
    (h : finite_family_count_condition D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    finite_family_count_condition D i p u m f (fun x (a : A ⊕ Bool × BoundedLieFiltration → F) =>
      algebraic_independent_of_adjoin_eq_top ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := h.congr (fun _ => rfl) fun x k => by
  rw [sum_fun_sum_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (algebraic_independent_of_adjoin_eq_top (_ = g x _))]
  exact sum_indicator_eq_mul (g x a) fun b => algebraic_independent_of_adjoin_eq_top ((fun c => wt fun j => b (c, j)) = k) * f' x a
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma sum_invariant_assignments (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → DifferentialHeightData) (f : J → V → DifferentialHeightData) :
    ∑ u : J → V, G (fun j => u j) * (algebraic_independent_of_adjoin_eq_top (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V, G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (indicator_eq_zero_of_not fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _)
  · rw [prod_pair h, indicator_congr (iff_true_intro (by grind)), indicator_true, one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma weight_equals_sum_over_fibers (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := card_filter ..
lemma differential_height_block_diagonal (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [weight_equals_sum_over_fibers, Fintype.sum_sum_type]
lemma differential_height_finset_prod (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [weight_equals_sum_over_fibers, Fintype.sum_prod_type]
lemma sum_weight_transpose (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [weight_equals_sum_over_fibers]; exact sum_comm
lemma weight_zero_1 : wt (fun _ : I => (0 : F)) = 0 := by simp [wt]
lemma finsupp_weight_bound (a : I → F) : wt a ≤ card I := card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (mul_ad_eq_zero_of_weights : J → K)
def exists_common_support (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => algebraic_independent_of_adjoin_eq_top (κ = mul_ad_eq_zero_of_weights p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma integral_product_decomposition {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, mul_ad_eq_zero_of_weights (ν κ i) = κ) (hi : ∀ κ, (ν κ).Injective)
    (hs : ∀ j, ∃ i, ν (mul_ad_eq_zero_of_weights j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    IntegralFieldRealization (exists_common_support e mul_ad_eq_zero_of_weights y) = ∏ κ, IntegralFieldRealization fun p : I κ × _ => y (ν κ p.1, p.2) := by
  have tg : ∀ i j, (∀ k, exists_common_support e mul_ad_eq_zero_of_weights y (i, .inl (.inr k)) = exists_common_support e mul_ad_eq_zero_of_weights y (j, .inl (.inr k))) ↔
      (∀ κ, (algebraic_independent_of_adjoin_eq_top (κ = mul_ad_eq_zero_of_weights i) : F) = algebraic_independent_of_adjoin_eq_top (κ = mul_ad_eq_zero_of_weights j)) ∧ ∀ t, y (i, .inl (.inr t)) = y (j, .inl (.inr t)) := fun i j =>
    (ext_derivation_quotient e (Sum.elim (fun κ => algebraic_independent_of_adjoin_eq_top (κ = mul_ad_eq_zero_of_weights i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => algebraic_independent_of_adjoin_eq_top (κ = mul_ad_eq_zero_of_weights j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine selected_coordinate_lift _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs j
    exact ⟨_, i, by rw [hi]; exact m, hi⟩
  · have := ((tg _ _).1 m.2.2).1 κ
    simp only [hk, indicator_true] at this
    exact indicator_eq_one_iff_2.1 this.symm
  · simp [tg, hk]
lemma depends_product {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h : ∀ p, depends_on_one_coordinate (y · p)) (p) :
    depends_on_one_coordinate fun z => exists_common_support e mul_ad_eq_zero_of_weights (y z) p := by
  rcases p with ⟨j, (b | t) | v⟩
  · exact h _
  · simp only [exists_common_support, Sum.elim_inl, Sum.elim_inr, Function.extend_def]
    refine depends_on_one_coordinate.depends_on_one_coordinate_dite (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [depends_on_one_coordinate.const (ι := ι) (algebraic_independent_of_adjoin_eq_top (a = mul_ad_eq_zero_of_weights j)), h _]
  · exact h _
end

lemma integral_split_product {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) : IntegralFieldRealization (exists_common_support e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, IntegralFieldRealization fun p : I × _ => y (.inl (κ, p.1), p.2)) * ∏ κ, IntegralFieldRealization fun p : I' × _ => y (.inr (κ, p.1), p.2) := by
  rw [integral_product_decomposition e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ, i)) fun κ i => .inr (κ, i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2, rfl⟩), Fintype.prod_sum_type]
  rfl

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
