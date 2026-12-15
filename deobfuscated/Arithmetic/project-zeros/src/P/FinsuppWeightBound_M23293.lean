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
variable {D i u m m' : ℕ} {p : MonomialParameters} {X A BoundedLieFiltration : Type} [Fintype A] [Fintype BoundedLieFiltration] {f : X → DifferentialHeightData}
  {f' : X → A → DifferentialHeightData} {n : X → A → Bool → ℕ}
lemma masked_coefficient_pair_identity (h : ∀ x, finite_family_count_condition D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) :
    finite_family_count_condition D i p u m f f' n :=
  fun x => h x ()
lemma finite_condition_specialize (h : finite_family_count_condition D i p u m f f' n) (x : X) :
    finite_family_count_condition D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x :=
  fun _ => h x
lemma count_condition_of_zero (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : finite_family_count_condition D i p u m f f' n :=
  ((finite_family_count_condition.const (f := fun _ : X => (0 : DifferentialHeightData)) (m := 0) (fun _ => LieSupportProjector.exists_bounded_local_ideal_expansion) fun _ => by simp).mono
    (Nat.zero_le _) (Nat.zero_le _)).congr h fun _ _ => by simp [h']
lemma family_count_mul (h : finite_family_count_condition D i p u m f f' n) (M : X → DifferentialHeightData) (he : ∀ x, LieSupportProjector 0 i (M x))
    (hn : ∀ x, isi_100 D (M x) ≤ 2 ^ m') :
    finite_family_count_condition D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.combine_projector_height_bounds (fun x (_ : Unit) => M x) (fun x _ => x) (fun x _ => he x) fun x => by
    simpa using hn x).congr (fun _ => by simp) fun _ _ => by simp [Fintype.sum_prod_type]
lemma finite_condition_congr_1 (h : finite_family_count_condition D i p u m f f' n) {n' : X → A → Bool → ℕ}
    (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    finite_family_count_condition D i p u m f f' n' :=
  h.congr (fun _ => rfl) fun x _ => sum_congr rfl fun a _ => by
    by_cases z : f' x a = 0 <;> simp [z, e]
lemma filtration_indicator_bound {f' : X → (A → F) → DifferentialHeightData} {g : X → (A → F) → Bool × BoundedLieFiltration → F}
    (h : finite_family_count_condition D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    finite_family_count_condition D i p u m f (fun x (a : A ⊕ Bool × BoundedLieFiltration → F) =>
      algebraic_independent_of_adjoin_eq_top ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine h.congr (fun _ => rfl) fun x k => ?_
  rw [sum_fun_sum_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (g x a) fun b hb => by simp [hb]]
  simp
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma sum_invariant_assignments (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → DifferentialHeightData) (f : J → V → DifferentialHeightData) :
    ∑ u : J → V, G (fun j => u j) * (algebraic_independent_of_adjoin_eq_top (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V,
        G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  have hπ : ∀ j, ¬ R j → R (π j) := by grind
  let φ : ({j // R j} → V) → J → V := fun v j => if c : R j then v ⟨j, c⟩ else v ⟨π j, hπ j c⟩
  have hR : ∀ v (j : {j // R j}), φ v j = v j := fun v j => by simp [φ, j.2]
  have hP : ∀ v j, φ v (π j) = φ v j := fun v j => by simp only [φ]; split_ifs <;> grind
  symm
  refine sum_of_injOn φ (fun v _ w _ e => funext fun j => by simpa only [hR] using congrFun e j)
    (by simp) (fun u _ hu => ?_) fun v _ => ?_
  · rw [indicator_eq_zero_of_not, zero_mul, mul_zero]
    refine fun hc => hu ⟨fun j => u j, by simp, funext fun j => ?_⟩
    by_cases c : R j <;> simp [φ, c, hc j]
  · rw [indicator_eq_one_of_true fun j => (hP v j).symm, one_mul, prod_pair h]
    simp only [hR, hP]
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma weight_equals_sum_over_fibers (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := by
  simp [wt]
lemma differential_height_block_diagonal (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [weight_equals_sum_over_fibers, Fintype.sum_sum_type]
lemma differential_height_finset_prod (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [weight_equals_sum_over_fibers, Fintype.sum_prod_type]
lemma sum_weight_transpose (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [weight_equals_sum_over_fibers]
  exact sum_comm
lemma weight_zero_1 : wt (fun _ : I => (0 : F)) = 0 := by
  simp [wt]
lemma finsupp_weight_bound (a : I → F) : wt a ≤ card I :=
  card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (mul_ad_eq_zero_of_weights : J → K)
def exists_common_support (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => algebraic_independent_of_adjoin_eq_top (κ = mul_ad_eq_zero_of_weights p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma integral_product_decomposition {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, mul_ad_eq_zero_of_weights (ν κ i) = κ)
    (hi : ∀ κ, (ν κ).Injective) (hs : ∀ j, ∃ i, ν (mul_ad_eq_zero_of_weights j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    IntegralFieldRealization (exists_common_support e mul_ad_eq_zero_of_weights y) = ∏ κ, IntegralFieldRealization fun p : I κ × _ => y (ν κ p.1, p.2) := by
  refine selected_coordinate_lift (fun κ p => y (ν κ p.1, p.2)) _ ν (fun j hj => ?_) fun κ i _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_, fun j _ => ⟨fun q => hi κ q, ?_⟩⟩
  · obtain ⟨i, q⟩ := hs j
    exact ⟨mul_ad_eq_zero_of_weights j, i, by rw [q]; exact hj, q⟩
  · have q := m.2.2 (e (.inl κ))
    simp only [exists_common_support, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply, hk] at q
    exact indicator_eq_one_iff_2.1 (q.symm.trans (indicator_eq_one_of_true trivial))
  · simp only [exists_common_support, Sum.elim_inl, Sum.elim_inr]
    rw [ext_derivation_quotient]
    simp [Sum.forall, hk]
lemma depends_product {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F}
    (h : ∀ p, depends_on_one_coordinate (y · p)) (p) :
    depends_on_one_coordinate fun z => exists_common_support e mul_ad_eq_zero_of_weights (y z) p := by
  obtain ⟨j, (b | t) | v⟩ := p
  · exact h (j, .inl (.inl b))
  · by_cases q : ∃ a, e a = t
    · obtain ⟨a | t, rfl⟩ := q <;>
        simp only [exists_common_support, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply]
      exacts [depends_on_one_coordinate.const _, h (j, .inl (.inr t))]
    · simp only [exists_common_support, Sum.elim_inl, Sum.elim_inr, Function.extend_apply' _ _ _ q, Pi.zero_apply]
      exact depends_on_one_coordinate.const _
  · exact h (j, .inr v)
end

lemma integral_split_product {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) :
    IntegralFieldRealization (exists_common_support e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, IntegralFieldRealization fun p : I × _ => y (.inl (κ, p.1), p.2)) *
        ∏ κ, IntegralFieldRealization fun p : I' × _ => y (.inr (κ, p.1), p.2) :=
  (integral_product_decomposition e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (fun | .inl κ => fun i => .inl (κ, i) | .inr κ => fun i => .inr (κ, i))
    (by rintro (κ | κ) i <;> rfl) (by rintro (κ | κ) a b ⟨⟩ <;> rfl)
    (by rintro (⟨κ, i⟩ | ⟨κ, i⟩) <;> exact ⟨i, rfl⟩) y).trans (Fintype.prod_sum_type _)

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
