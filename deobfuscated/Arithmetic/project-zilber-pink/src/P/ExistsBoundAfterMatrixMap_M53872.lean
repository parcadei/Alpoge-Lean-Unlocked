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

theorem transfer_of_unit_evaluation {e : Moc_101 B} {e' : Moc_101 A} {φ : B → A} (hφ : Function.Injective φ)
    {ψ : B → ∀ l, e.X l} (he : WeightlessPointMass e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0)
    (bounded_field_representation_one : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (aeval_factorization : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) →
      ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (outside_exceptional_primes : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.wei_121 ≤ e'.wei_121) : (push e φ).labelled_configuration_relation e' := by
  classical
  have key : ∀ α x x', (∏ z, (common_placement e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 →
      ∃ β, α = φ β ∧ x' = ψ' β := by
    intro α x x' h
    obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
      ⟨0, mem_insert_self _ _⟩ (mem_univ _))).1
    exact aeval_factorization α x' β₀ (right_ne_zero_of_mul h) hβ₀
  refine .single ⟨hd, common_placement e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => not_not.1 fun h =>
        hx' (by obtain ⟨β', h1, rfl⟩ := key _ x x' h; rw [hφ h1]), bounded_field_representation_one, mul_one]
      simp only [push, hφ.extend_apply]
      by_cases hx : x = ψ β
      · subst hx
        rw [he.one]
        refine (prod_eq_one fun _ _ => ?_).symm
        exact if_pos ⟨β, fun _ _ => rfl, fun _ _ => rfl⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        rw [he.zero β x hx]
        refine (prod_eq_zero (mem_univ ((common_placement e e' ψ ψ').p l)) ?_).symm
        simp only [common_placement]
        refine if_neg ?_
        rintro ⟨β', h1, h2⟩
        exact hl ((h1 l rfl).trans (outside_exceptional_primes l β β' h2).symm)
    · rw [show (push e φ).T α x = 0 from congrFun (Function.extend_apply' _ _ _ hα) x]
      exact (sum_eq_zero fun x' _ => not_not.1 fun h =>
        hα ((key α x x' h).imp fun _ h1 => h1.1.symm)).symm
  · simpa [Moc_101.norm_sum_le_homogeneous_card, push, hwt, sum_eq_zero fun l _ => he.wt l (x l)] using hw

theorem WeightlessPointMass.eq_of_point_mass_ne_zero_1 {e : Moc_101 A} {ψ} (h : WeightlessPointMass e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  not_not.1 fun eva_108 => hx (h.zero ω x eva_108)

theorem weight_condition_of_fiber_comparison {e e' : Moc_101 A} {ψ ψ'} (he : WeightlessPointMass e ψ) (lie_bracket_eq_zero_of_ne : WeightlessPointMass e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (outside_exceptional_primes : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.wei_121 ≤ e'.wei_121) : e.labelled_configuration_relation e' := by
  have := transfer_of_unit_evaluation Function.injective_id he ψ' lie_bracket_eq_zero_of_ne.wt lie_bracket_eq_zero_of_ne.one
    (fun α _ _ hx _ => ⟨α, rfl, lie_bracket_eq_zero_of_ne.eq_of_point_mass_ne_zero_1 hx⟩) hd outside_exceptional_primes hw
  rwa [push, Function.extend_id] at this

namespace WeightlessPointMass
variable {e : Moc_101 A} {ψ : A → ∀ l, e.X l} {e' : Moc_101 B} {ψ' : B → ∀ l, e'.X l}

theorem finite_family_of_curried_bounds (A : Type) [Fintype A] : WeightlessPointMass (Moc_101.finite_family_of_curried_bounds A) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ x hx => if_neg fun h => hx (funext fun _ => h), fun _ _ => rfl⟩

theorem up (h : WeightlessPointMass e ψ) (c : ℝ) : WeightlessPointMass (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem flat_condition_transpose (h : WeightlessPointMass e ψ) : WeightlessPointMass e.flat_condition_transpose ψ := ⟨h.one, h.zero, h.wt⟩
theorem eval_weighted_homogeneous_scale (h : WeightlessPointMass e ψ) (t : ℝ) : WeightlessPointMass (e.eval_weighted_homogeneous_scale t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem exi_108 (h : WeightlessPointMass e ψ) (f : B → A) : WeightlessPointMass (e.exi_108 f) fun β => ψ (f β) :=
  ⟨fun β => h.one (f β), fun β => h.zero (f β), h.wt⟩

theorem mul (h : WeightlessPointMass e ψ) (h' : WeightlessPointMass e' ψ') :
    WeightlessPointMass (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := not_not.1 fun h0 => hx <| funext fun
    | .inl l => congrFun (h.eq_of_point_mass_ne_zero_1 (left_ne_zero_of_mul h0)) l
    | .inr l => congrFun (h'.eq_of_point_mass_ne_zero_1 (right_ne_zero_of_mul h0)) l
  wt
    | .inl l, x => h.wt l x
    | .inr l, x => h'.wt l x

theorem wei_100 {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, Moc_101 (A p)}
    {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, WeightlessPointMass (e p) (ψ p)) : WeightlessPointMass (Moc_101.wei_100 e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one (ω p)
  zero ω x hx := by
    obtain ⟨⟨p, l⟩, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ p) ((h p).zero (ω p) _ fun hq => hl (congrFun hq l))
  wt l := (h l.1).wt l.2

end WeightlessPointMass

private theorem push_transpose_apply (a : ι → Moc_101 B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ)
    (i : ι) (β : B) :
    (Moc_101.eval_sum_elim_eq_algebra_map_mul fun i => push (a i) φ).T (i, φ β) = (Moc_101.eval_sum_elim_eq_algebra_map_mul a).T (i, β) := by
  funext z
  simp only [Moc_101.eval_sum_elim_eq_algebra_map_mul, push, hφ.extend_apply]

private theorem push_transpose_zero_off_range (a : ι → Moc_101 B) [Fintype ι] {φ : B → A} {p : ι × A}
    (hp : p ∉ Set.range (Prod.map id φ)) (z) : (Moc_101.eval_sum_elim_eq_algebra_map_mul fun i => push (a i) φ).T p z = 0 := by
  obtain ⟨i, α⟩ := p
  simp [Moc_101.eval_sum_elim_eq_algebra_map_mul, push, Function.extend_apply' (f := φ) _ _ α fun ⟨β, h⟩ => hp ⟨(i, β), by simp [h]⟩,
    FiniteVariableFamily.partial_assignment_value]

theorem homogeneous_ex_eq_exp [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → Moc_101 B) (a : ι → Moc_101 B) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s b a m).ex F G =
      Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (homogeneous_zero_of_linear_tests s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  set P' := homogeneous_zero_of_linear_tests s (fun k => push (b k) φ) (fun i => push (a i) φ) m
  have hT : P'.T = (homogeneous_zero_of_linear_tests s b a m).T := by
    funext z
    simp only [P', homogeneous_zero_of_linear_tests, FiniteVariableFamily.up, matrix_relation_of_modular_compatibility]
    refine (Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => sum_eq_zero fun _ _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
        (push_transpose_zero_off_range b h _)) _) fun ⟨k, β⟩ => ?_).symm
    refine Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => mul_eq_zero_of_right _ (push_transpose_zero_off_range a h _)) fun ⟨i, α⟩ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by split_ifs <;> simp_all [hφ.eq_iff])
      (congrFun (push_transpose_apply b hφ k β) _).symm) (congrFun (push_transpose_apply a hφ i α) _).symm
  have h : P' = ((homogeneous_zero_of_linear_tests s b a m).restrict_ultrascale P'.T).up
      (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [P', homogeneous_zero_of_linear_tests, FiniteVariableFamily.up, FiniteVariableFamily.restrict_ultrascale, matrix_relation_of_modular_compatibility, Moc_101.eval_sum_elim_eq_algebra_map_mul, push]
    congr 1
    ring
  rw [h, hT, FiniteVariableFamily.ex_up_eq_int_cast, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
    one_mul]
  rfl

end Ari_102.FiniteConfigurations.PeriodMatrix
