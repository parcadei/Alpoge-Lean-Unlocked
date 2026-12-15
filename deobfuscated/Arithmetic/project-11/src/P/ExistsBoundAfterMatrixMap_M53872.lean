module

public import P.ExistsBoundAfterMatrixMap_M03255

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {A B ι κ : Type}

structure WeightlessPointMass (e : Moc_101 A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : Moc_101 B) (φ : B → A) : Moc_101 A := { e with T := Function.extend φ e.T 0 }

private theorem place_sum_eq_infinite_add_finite {e : Moc_101 A} (h : ∀ l x, e.wt l x = 0) (x : ∀ l, e.X l) : e.norm_sum_le_homogeneous_card x = e.wei_121 := by
  simp [Moc_101.norm_sum_le_homogeneous_card, h]

open Classical in
private def common_placement (e : Moc_101 B) (e' : Moc_101 A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    CommonPlacement ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset double_block_equiv)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem transfer_of_unit_evaluation {e : Moc_101 B} {e' : Moc_101 A} {φ : B → A} (hφ : Function.Injective φ) {ψ : B → ∀ l, e.X l}
    (he : WeightlessPointMass e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0) (bounded_field_representation_one : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (aeval_factorization : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) → ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (outside_exceptional_primes : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.wei_121 ≤ e'.wei_121) : (push e φ).labelled_configuration_relation e' := by
  classical
  refine Relation.ReflTransGen.single ⟨hd, common_placement e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · have key : ∀ x', (∏ z, (common_placement e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 → ∃ β, α = φ β ∧ x' = ψ' β := by
      intro x' h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      have h₀ := prod_ne_zero_iff.1 h₁ ⟨0, mem_insert_self _ _⟩ (mem_univ _)
      obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 h₀).1
      exact aeval_factorization α x' β₀ h₂ hβ₀
    by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => by
        by_contra h
        obtain ⟨β', h₁, h₂⟩ := key x' h
        exact hx' (hφ h₁ ▸ h₂)]
      change Function.extend φ e.T 0 (φ β) x = _
      rw [hφ.extend_apply, bounded_field_representation_one, mul_one]
      by_cases hx : x = ψ β
      · subst hx
        exact (he.one β).trans (prod_eq_one fun z _ => ite_eq_left ⟨β, fun l _ => rfl, fun _ _ => rfl⟩).symm
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        refine (he.zero β x hx).trans
          (prod_eq_zero (mem_univ ((common_placement e e' ψ ψ').p l)) (ite_eq_right ?_)).symm
        rintro ⟨β', h₁, h₂⟩
        exact hl ((h₁ l rfl).trans (outside_exceptional_primes l β β' h₂).symm)
    · change Function.extend φ e.T 0 α x = _
      rw [Function.extend_apply' _ _ _ hα]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_contra h
      obtain ⟨β, h₁, -⟩ := key x' h
      exact hα ⟨β, h₁.symm⟩
  · rw [place_sum_eq_infinite_add_finite (e := push e φ) he.wt, place_sum_eq_infinite_add_finite hwt]
    exact hw

theorem push_id (e : Moc_101 A) : push e id = e := by
  unfold push
  rw [Function.extend_id]

theorem WeightlessPointMass.eq_of_point_mass_ne_zero_1 {e : Moc_101 A} {ψ} (h : WeightlessPointMass e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem weight_condition_of_fiber_comparison {e e' : Moc_101 A} {ψ ψ'} (he : WeightlessPointMass e ψ) (lie_bracket_eq_zero_of_ne : WeightlessPointMass e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (outside_exceptional_primes : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.wei_121 ≤ e'.wei_121) : e.labelled_configuration_relation e' := by
  have := transfer_of_unit_evaluation Function.injective_id he ψ' lie_bracket_eq_zero_of_ne.wt lie_bracket_eq_zero_of_ne.one
    (fun α _ _ h _ => ⟨α, rfl, lie_bracket_eq_zero_of_ne.eq_of_point_mass_ne_zero_1 h⟩) hd outside_exceptional_primes hw
  rwa [push_id] at this

namespace WeightlessPointMass
variable {e : Moc_101 A} {ψ : A → ∀ l, e.X l} {e' : Moc_101 B} {ψ' : B → ∀ l, e'.X l}

theorem finite_family_of_curried_bounds (A : Type) [Fintype A] : WeightlessPointMass (Moc_101.finite_family_of_curried_bounds A) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right fun H => h (funext fun _ => H)
  wt _ _ := rfl

theorem up (h : WeightlessPointMass e ψ) (c : ℝ) : WeightlessPointMass (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem flat_condition_transpose (h : WeightlessPointMass e ψ) : WeightlessPointMass e.flat_condition_transpose ψ := ⟨h.one, h.zero, h.wt⟩
theorem eval_weighted_homogeneous_scale (h : WeightlessPointMass e ψ) (t : ℝ) : WeightlessPointMass (e.eval_weighted_homogeneous_scale t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem exi_108 (h : WeightlessPointMass e ψ) (f : B → A) : WeightlessPointMass (e.exi_108 f) fun β => ψ (f β) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : WeightlessPointMass e ψ) (h' : WeightlessPointMass e' ψ') :
    WeightlessPointMass (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := by
    by_contra H
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 H
    refine hx (funext ?_)
    rintro (l | l)
    exacts [congrFun (h.eq_of_point_mass_ne_zero_1 h₁) l, congrFun (h'.eq_of_point_mass_ne_zero_1 h₂) l]
  wt := by
    rintro (l | l) x
    exacts [h.wt l x, h'.wt l x]

theorem wei_100 {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, Moc_101 (A p)} {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, WeightlessPointMass (e p) (ψ p)) : WeightlessPointMass (Moc_101.wei_100 e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one _
  zero ω x hx := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ l.1) ((h l.1).zero _ _ fun H => hl (congrFun H l.2))
  wt l x := (h l.1).wt l.2 x

end WeightlessPointMass

private theorem push_transpose_apply (a : ι → Moc_101 B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ) (i : ι) (β : B) :
    (Moc_101.eval_sum_elim_eq_algebra_map_mul fun i => push (a i) φ).T (i, φ β) = (Moc_101.eval_sum_elim_eq_algebra_map_mul a).T (i, β) := by
  funext z
  simp only [Moc_101.eval_sum_elim_eq_algebra_map_mul, push, hφ.extend_apply]

private theorem push_transpose_zero_off_range (a : ι → Moc_101 B) [Fintype ι] {φ : B → A} (i : ι) {α : A} (hα : α ∉ Set.range φ) :
    (Moc_101.eval_sum_elim_eq_algebra_map_mul fun i => push (a i) φ).T (i, α) = 0 := by
  funext z
  simp only [Moc_101.eval_sum_elim_eq_algebra_map_mul, push, Function.extend_apply' _ _ _ hα, FiniteVariableFamily.partial_assignment_value, Pi.zero_apply, ite_self, sum_const_zero]

theorem homogeneous_ex_eq_exp [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → Moc_101 B) (a : ι → Moc_101 B) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s b a m).ex F G = Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (homogeneous_zero_of_linear_tests s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  classical
  have hT : (homogeneous_zero_of_linear_tests s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T = (homogeneous_zero_of_linear_tests s b a m).T := by
    funext z
    simp only [homogeneous_zero_of_linear_tests, FiniteVariableFamily.up, matrix_relation_of_modular_compatibility, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun k _ => (Fintype.sum_of_injective φ hφ _ _ (fun α hα => ?_) fun β => ?_).symm
    · refine sum_eq_zero fun i _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact congrFun (push_transpose_zero_off_range b k hα) _
    · simp only [push_transpose_apply _ hφ]
      rfl
  have h : (homogeneous_zero_of_linear_tests s (fun k => push (b k) φ) (fun i => push (a i) φ) m) =
      ((homogeneous_zero_of_linear_tests s b a m).restrict_ultrascale (homogeneous_zero_of_linear_tests s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T).up
        (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [homogeneous_zero_of_linear_tests, FiniteVariableFamily.up, FiniteVariableFamily.restrict_ultrascale, matrix_relation_of_modular_compatibility, Moc_101.eval_sum_elim_eq_algebra_map_mul, push]
    congr 1
    ring
  rw [h, hT, FiniteVariableFamily.ex_up_eq_int_cast, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

end Ari_102.FiniteConfigurations.PeriodMatrix
