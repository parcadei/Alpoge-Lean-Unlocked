import P.MeasureBoundOfPrimeDecomposition_M57609

open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial MonodromySubspaceConditions exists_field_extension_of_integral)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 weighted_span_value coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero)

noncomputable section
namespace w_arith.PrimeSumEstimates.MonoidPolynomials

section Grading
variable {K : Type} [Field K] {M : Fin_101.{0} K} {κ : Type} (G : MonodromySubspaceConditions M κ)

theorem frame_matrix_empty : G.thi_100 ∅ = 0 := by simp [MonodromySubspaceConditions.thi_100]

open Classical in
theorem frame_projection_mul (s : Set κ) (t : κ) :
    G.thi_100 s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.frame_matrix_singleton t, G.frame_matrix_mul]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, frame_matrix_empty]

open Classical in
theorem projection_mul_projection (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.ske_100 _ _ h

theorem shifted_gaussian_sum_le : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem frame_projection_eq_sum (s : Finset κ) : G.thi_100 ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frame_matrix_empty]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.frame_matrix_disjoint_union (by simpa using ha), G.frame_matrix_singleton, ih,
      Finset.sum_insert ha]

theorem lifting_weight_le_relative_weight (x y : M.toint_102.admissible_endomorphisms) (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [shifted_gaussian_sum_le, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem mul_proj_eq_zero_of_blocks_zero {x : M.toint_102.admissible_endomorphisms} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [shifted_gaussian_sum_le, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem eq_zero_of_all_blocks_zero {x : M.toint_102.admissible_endomorphisms} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [shifted_gaussian_sum_le, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => mul_proj_eq_zero_of_blocks_zero G (h u)

theorem mem_fg_adjoin_iff_frame_fixes_coordinates {s : Set κ} {x : Unit → M.toint_102.W} :
    x ∈ (G.fg_adjoin_and_is_transcendence_basis s).1 ↔ ∀ i, (G.thi_100 s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.toint_102.admissible_endomorphisms => f.1 (y i)) (G.frame_matrix_mul s s)
  simpa [Set.inter_self] using e

def CompatibleScaleExtensions [Add κ] (f : M.toint_102.admissible_endomorphisms) (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem projection_mul_eq_mul_shifted_projection [Add κ] {f : M.toint_102.admissible_endomorphisms} {δ : κ} (hf : CompatibleScaleExtensions G f δ)
    (s : Set κ) : G.thi_100 s * f = f * G.thi_100 {t | t + δ ∈ s} := by
  classical
  calc G.thi_100 s * f = ∑ u ∈ G.π.support, G.thi_100 s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, shifted_gaussian_sum_le, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, frame_projection_mul]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * G.thi_100 {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [MonodromySubspaceConditions.thi_100, Finsupp.sum]

theorem commute_frame_projection [Add κ] {f : M.toint_102.admissible_endomorphisms} {δ : κ} (hf : CompatibleScaleExtensions G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (G.thi_100 s) := by
  rw [Commute, SemiconjBy, projection_mul_eq_mul_shifted_projection G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem CompatibleScaleExtensions.mul [AddSemigroup κ] {f g : M.toint_102.admissible_endomorphisms} {δ δ' : κ} (hf : CompatibleScaleExtensions G f δ)
    (hg : CompatibleScaleExtensions G g δ') : CompatibleScaleExtensions G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem CompatibleScaleExtensions.pow [AddMonoid κ] {f : M.toint_102.admissible_endomorphisms} {δ : κ} (hf : CompatibleScaleExtensions G f δ) (n : ℕ) :
    CompatibleScaleExtensions G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem mem_bot_iff_eq_zero {x : Unit → M.toint_102.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.bot_val, Submodule.mem_bot]

theorem endomorphism_mul_apply_1 (f g : M.toint_102.admissible_endomorphisms) (w : M.toint_102.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

section relation_action_condition
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} {dep : ι → ℕ} (G : MonodromySubspaceConditions M (RelationTerm dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : RelationTerm dep → V)

def relation_action_condition (c c' : (RelationTerm dep → ℕ) → V) (F : AddMonoidAlgebra M.toint_102.admissible_endomorphisms (Mat_100 dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (RelationTerm dep → ℕ) → V} {F F' : AddMonoidAlgebra M.toint_102.admissible_endomorphisms (Mat_100 dep)}
  {w w' : V}

theorem relation_action_condition.mono [IsOrderedAddMonoid V] (h : relation_action_condition G wt c c' F w) (hw : w' ≤ w) :
    relation_action_condition G wt c c' F w' :=
  fun a t t' eva_108 => (add_le_add_right hw _).trans (h a t t' eva_108)

theorem relation_action_zero : relation_action_condition G wt c c' 0 w := fun a t t' eva_108 => by simp at eva_108

theorem relation_action_condition.add (h : relation_action_condition G wt c c' F w) (h' : relation_action_condition G wt c c' F' w) :
    relation_action_condition G wt c c' (F + F') w := by
  intro a t t' eva_108
  by_contra hlt
  apply eva_108
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem relation_action_condition.fg_adjoin_and_is_transcendence_basis (h : relation_action_condition G wt c c' F w) (h' : relation_action_condition G wt c c' F' w) :
    relation_action_condition G wt c c' (F - F') w := by
  intro a t t' eva_108
  by_contra hlt
  apply eva_108
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem relation_action_condition_sum {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.toint_102.admissible_endomorphisms (Mat_100 dep)} (h : ∀ k ∈ s, relation_action_condition G wt c c' (F k) w) :
    relation_action_condition G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (relation_action_zero : relation_action_condition G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem relation_action_single {m : Mat_100 dep} {f : M.toint_102.admissible_endomorphisms}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    relation_action_condition G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' eva_108
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at eva_108
  split_ifs at eva_108 with ha
  · subst ha; exact h t t' eva_108
  · simp at eva_108

theorem relation_action_condition.mul [IsOrderedAddMonoid V] (h' : relation_action_condition G wt c' c'' F' w')
    (h : relation_action_condition G wt c c' F w) : relation_action_condition G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' eva_108
  by_contra hlt
  apply eva_108
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [lifting_weight_le_relative_weight]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem relation_action_one_of_le (hc : ∀ t, c t ≤ c' t) : relation_action_condition G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine relation_action_single fun t t' eva_108 => ?_
  rw [mul_one, projection_mul_projection] at eva_108
  split_ifs at eva_108 with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl eva_108

theorem relation_action_condition.pow [IsOrderedAddMonoid V] (h : relation_action_condition G wt c c F w) (n : ℕ) :
    relation_action_condition G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (relation_action_one_of_le fun _ => le_rfl : relation_action_condition G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem relation_action_condition.relation_action_pow [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.toint_102.admissible_endomorphisms (Mat_100 dep)} {x : V} (hA : relation_action_condition G wt c c A x)
    (hB : relation_action_condition G wt c c B x) (hAB : relation_action_condition G wt c c (A - B) (x + x)) (v : ℕ) :
    relation_action_condition G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact relation_action_zero
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

theorem relation_action_constant {f : M.toint_102.admissible_endomorphisms} {δ : RelationTerm dep → ℕ} (hf : CompatibleScaleExtensions G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : relation_action_condition G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine relation_action_single fun t t' eva_108 => ?_
  rw [mul_assoc, hf t, ← mul_assoc, projection_mul_projection] at eva_108
  split_ifs at eva_108 with ht
  · subst ht; simpa using h t
  · simp at eva_108

theorem relation_action_constant_1 {s : Set (RelationTerm dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    relation_action_condition G wt c c' (AddMonoidAlgebra.single 0 (G.thi_100 s)) w := by
  refine relation_action_single fun t t' eva_108 => ?_
  rw [mul_assoc, frame_projection_mul] at eva_108
  split_ifs at eva_108 with hs
  · rw [projection_mul_projection] at eva_108
    split_ifs at eva_108 with ht
    · subst ht; simpa using h _ hs
    · simp at eva_108
  · simp at eva_108

theorem relation_action_variable [IsOrderedAddMonoid V] (β : RelationTerm dep) :
    relation_action_condition G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine relation_action_single fun t t' eva_108 => ?_
  rw [mul_one, projection_mul_projection] at eva_108
  split_ifs at eva_108 with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at eva_108

theorem relation_action_zero_weight [IsOrderedAddMonoid V] (hw : ∀ a : Mat_100 dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.toint_102.admissible_endomorphisms (Mat_100 dep)) :
    relation_action_condition G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end relation_action_condition

section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : RelationTerm dep → V)

def weighted_relation_sum (S : Finset (RelationTerm dep)) (t : RelationTerm dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem weighted_relation_sum_eq_zero (t : RelationTerm dep → ℕ) : weighted_relation_sum wt Finset.univ t = 0 := by
  simp [weighted_relation_sum]

theorem weighted_sum_add_single_1 {S : Finset (RelationTerm dep)} {β : RelationTerm dep} (hβ : β ∈ S) (n : ℕ)
    (t : RelationTerm dep → ℕ) : weighted_relation_sum wt S (t + Pi.single β n) = weighted_relation_sum wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem weighted_sum_insert {S : Finset (RelationTerm dep)} {β : RelationTerm dep} (hβ : β ∉ S)
    (t : RelationTerm dep → ℕ) : weighted_relation_sum wt (insert β S) t = weighted_relation_sum wt S t - t β • wt β := by
  rw [weighted_relation_sum, weighted_relation_sum, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem weighted_sum_add_finsupp {S : Finset (RelationTerm dep)} (s : Mat_100 dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : RelationTerm dep → ℕ) :
    weighted_relation_sum wt S (t + s) = weighted_relation_sum wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, weighted_relation_sum, weighted_relation_sum]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end w_arith.PrimeSumEstimates.MonoidPolynomials
