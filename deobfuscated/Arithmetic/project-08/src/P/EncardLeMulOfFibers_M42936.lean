module
public import P.EvalSectionAtPoint_M88671

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial

section Counting

variable {α β : Type*}

private theorem encard_le_mul_of_fibers (f : α → β) {s : Set α} {A : Set β} {a b : ℕ}
    (hs : ∀ z ∈ s, f z ∈ A) (hA : A.encard ≤ a) (hb : ∀ c ∈ A, {z ∈ s | f z = c}.encard ≤ b) :
    s.encard ≤ (a * b : ℕ) := by
  have hfin : A.Finite := Set.finite_of_encard_le_coe hA
  have hcard : (hfin.toFinset.card : ℕ∞) ≤ a := hfin.encard_eq_coe_toFinset_card ▸ hA
  calc s.encard ≤ (⋃ c ∈ hfin.toFinset, {z ∈ s | f z = c}).encard := by
        exact Set.encard_le_encard fun z hz =>
          Set.mem_iUnion₂.mpr ⟨f z, hfin.mem_toFinset.mpr (hs z hz), hz, rfl⟩
    _ ≤ ∑ c ∈ hfin.toFinset, {z ∈ s | f z = c}.encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ _c ∈ hfin.toFinset, (b : ℕ∞) :=
        Finset.sum_le_sum fun c hc => hb c (by simpa using hc)
    _ ≤ (a * b : ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
        gcongr

end Counting

variable {F : Type} [Field F]

private def bivariate_zero_set (G : F[X][X]) : Set (F × F) :=
  {z | G.evalEval z.1 z.2 = 0 ∧ ¬ bivariate_polynomial_specialization_condition G z.1}

private def plane_point_locus (G : F[X][X]) (p : F × F) : Set (F × F) :=
  {z | G.evalEval z.1 z.2 = 0 ∧ (G.evalEval z.1 p.2 = 0 ∨ G.evalEval p.1 z.2 = 0)}

variable {G : F[X][X]} {n : ℕ}

private theorem vertical_fiber_encard_le_degree (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (s : Set (F × F)) (hs : ∀ z ∈ s, G.evalEval z.1 z.2 = 0) (c : F) :
    {z ∈ s | z.1 = c}.encard ≤ n := by
  refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun y => (c, y)) _).trans (hx c))
  rintro ⟨x, y⟩ ⟨hz, rfl⟩
  exact ⟨y, hs _ hz, rfl⟩

private theorem encard_horizontal_fiber_le (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (s : Set (F × F)) (hs : ∀ z ∈ s, G.evalEval z.1 z.2 = 0) (c : F) :
    {z ∈ s | z.2 = c}.encard ≤ n := by
  refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun x => (x, c)) _).trans (hy c))
  rintro ⟨x, y⟩ ⟨hz, rfl⟩
  exact ⟨x, hs _ hz, rfl⟩

private theorem encard_bad_fibers_le
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (h_loc_9509 : {x : F | ¬ bivariate_polynomial_specialization_condition G x}.encard ≤ (3 * n ^ 2 : ℕ)) :
    (bivariate_zero_set G).encard ≤ (3 * n ^ 3 : ℕ) := by
  have := encard_le_mul_of_fibers Prod.fst (fun z hz => hz.2) h_loc_9509 fun c _ =>
    vertical_fiber_encard_le_degree hx (bivariate_zero_set G) (fun z hz => hz.1) c
  rwa [show 3 * n ^ 2 * n = 3 * n ^ 3 by ring] at this

private theorem encard_excluded_points_le
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n) (p : F × F) :
    (plane_point_locus G p).encard ≤ (2 * n ^ 2 : ℕ) := by
  let s₁ : Set (F × F) := {z | G.evalEval z.1 z.2 = 0 ∧ G.evalEval z.1 p.2 = 0}
  let s₂ : Set (F × F) := {z | G.evalEval z.1 z.2 = 0 ∧ G.evalEval p.1 z.2 = 0}
  have h₁ : s₁.encard ≤ (n * n : ℕ) :=
    encard_le_mul_of_fibers Prod.fst (A := {x | G.evalEval x p.2 = 0}) (fun z hz => hz.2)
      (hy p.2) fun c _ => vertical_fiber_encard_le_degree hx s₁ (fun z hz => hz.1) c
  have h₂ : s₂.encard ≤ (n * n : ℕ) :=
    encard_le_mul_of_fibers Prod.snd (A := {y | G.evalEval p.1 y = 0}) (fun z hz => hz.2)
      (hx p.1) fun c _ => encard_horizontal_fiber_le hy s₂ (fun z hz => hz.1) c
  calc (plane_point_locus G p).encard = (s₁ ∪ s₂).encard := by
        congr 1
        ext z
        simp only [plane_point_locus, s₁, s₂, Set.mem_union, Set.mem_ofPred_eq, and_or_left]
    _ ≤ s₁.encard + s₂.encard := Set.encard_union_le _ _
    _ ≤ (n * n : ℕ) + (n * n : ℕ) := add_le_add h₁ h₂
    _ = (2 * n ^ 2 : ℕ) := by push_cast; ring

private theorem exceptional_union_encard_bound
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (h_loc_9509 : {x : F | ¬ bivariate_polynomial_specialization_condition G x}.encard ≤ (3 * n ^ 2 : ℕ)) {j : ℕ} (p : Fin j → F × F) :
    (bivariate_zero_set G ∪ ⋃ i, plane_point_locus G (p i)).encard ≤ (3 * n ^ 3 + j * (2 * n ^ 2) : ℕ) := by
  calc _ ≤ (bivariate_zero_set G).encard + (⋃ i, plane_point_locus G (p i)).encard :=
        Set.encard_union_le _ _
    _ ≤ (3 * n ^ 3 : ℕ) + ∑ _i : Fin j, ((2 * n ^ 2 : ℕ) : ℕ∞) :=
        add_le_add (encard_bad_fibers_le hx h_loc_9509) <| (Set.encard_iUnion_le_of_fintype _).trans
          (Finset.sum_le_sum fun i _ => encard_excluded_points_le hx hy (p i))
    _ = (3 * n ^ 3 + j * (2 * n ^ 2) : ℕ) := by simp

private theorem extend_good_tuple {j : ℕ} {p : Fin j → F × F} (hp : point_configuration_condition G p) {z : F × F}
    (hz : G.evalEval z.1 z.2 = 0) (h_mem_1236 : z ∉ bivariate_zero_set G ∪ ⋃ i, plane_point_locus G (p i)) :
    point_configuration_condition G (Fin.snoc (α := fun _ => F × F) p z) := by
  simp only [Set.mem_union, Set.mem_iUnion, bivariate_zero_set, plane_point_locus, Set.mem_ofPred_eq,
    not_or, not_exists, hz, true_and, not_not] at h_mem_1236
  obtain ⟨h_loc_14836, h_mem_2460⟩ := h_mem_1236
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using ⟨hz, h_loc_14836⟩
    | cast i => simpa using hp.1 i
  · induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl hik
      | cast k => simpa using (h_mem_2460 k).1
    | cast i =>
      induction k using Fin.lastCases with
      | last => simpa using (h_mem_2460 i).2
      | cast k => simpa using hp.2 i k fun h => hik (by rw [h])

private theorem exists_good_curve_tuple {T : Set (F × F)} {m : ℕ}
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (h_loc_9509 : {x : F | ¬ bivariate_polynomial_specialization_condition G x}.encard ≤ (3 * n ^ 2 : ℕ))
    (hT : ∀ p ∈ T, G.evalEval p.1 p.2 = 0)
    (hcard : ((3 * n ^ 3 + m * (2 * n ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∀ j ≤ m, ∃ p : Fin j → F × F, (∀ i, p i ∈ T) ∧ point_configuration_condition G p := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih =>
    intro hj
    obtain ⟨p, hpT, hp⟩ := ih (by omega)
    have hlt : (bivariate_zero_set G ∪ ⋃ i, plane_point_locus G (p i)).encard < T.encard := by
      refine (exceptional_union_encard_bound hx hy h_loc_9509 p).trans_lt (lt_of_le_of_lt ?_ hcard)
      gcongr
      omega
    obtain ⟨z, h_loc_16434, h_mem_1236⟩ := Set.not_subset.mp fun h => (Set.encard_le_encard h).not_gt hlt
    refine ⟨Fin.snoc (α := fun _ => F × F) p z, fun i => ?_, extend_good_tuple hp (hT z h_loc_16434) h_mem_1236⟩
    induction i using Fin.lastCases with
    | last => simpa using h_loc_16434
    | cast i => simpa using hpT i

theorem finite_polynomial_extension_criterion : intermediate_field_basis_condition_2 := by
  intro h_le_6850 n d U hU F _ _ G T hd hG h2 hn hT hsq
  obtain ⟨hx, hy, h_loc_9509⟩ := h_le_6850 F G n hG h2 hn
  by_cases hcard : T.encard ≤ (3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) : ℕ)
  · exact hcard.trans (by unfold valuation_size_bound_2; exact_mod_cast Nat.le_add_right _ U)
  obtain ⟨p, hpT, hp⟩ := exists_good_curve_tuple hx hy h_loc_9509 hT (not_le.mp hcard) _ le_rfl
  set R := bivariate_zero_set G ∪ ⋃ i, plane_point_locus G (p i)
  have hS : T \ R ⊆ {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
      ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2} := by
    rintro z ⟨h_loc_16434, h_mem_1236⟩
    have hz := hT z h_loc_16434
    simp only [R, Set.mem_union, Set.mem_iUnion, bivariate_zero_set, plane_point_locus, Set.mem_ofPred_eq,
      not_or, not_exists, hz, true_and, not_not] at h_mem_1236
    obtain ⟨h_loc_14836, h_mem_2460⟩ := h_mem_1236
    refine ⟨hz, ?_, ?_⟩
    · have := h_loc_14836.2.aeval_derivative_ne_zero (x := z.2)
        (by rwa [coe_aeval_eq_eval, map_evalRingHom_eval])
      rwa [coe_aeval_eq_eval, derivative_map, map_evalRingHom_eval] at this
    · obtain ⟨q, hq⟩ := Finset.isSquare_prod (s := Finset.univ) _ fun i _ => hsq z h_loc_16434 (p i) (hpT i)
      have eva_108 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (sub_ne_zero.mpr ?_)
          (sub_ne_zero.mpr ?_)
        · rintro h
          exact (h_mem_2460 i).2 (h ▸ hz)
        · rintro h
          exact (h_mem_2460 i).1 (h ▸ hz)
      refine ⟨q, fun h0 => eva_108 (by rw [hq, h0, mul_zero]), by rw [hq, sq]⟩
  calc T.encard ≤ (R ∪ T \ R).encard := Set.encard_le_encard (by simp)
    _ ≤ R.encard + (T \ R).encard := Set.encard_union_le _ _
    _ ≤ (3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) : ℕ) + U :=
        add_le_add (exceptional_union_encard_bound hx hy h_loc_9509 p)
          ((Set.encard_le_encard hS).trans (hU F G p hd hG h2 hn hp))
    _ = valuation_size_bound_2 n U := by unfold valuation_size_bound_2; push_cast; ring

end Corollaries_1.ArithmeticHeights_1
