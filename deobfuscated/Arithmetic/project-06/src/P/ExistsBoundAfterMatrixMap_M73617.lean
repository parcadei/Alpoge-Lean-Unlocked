module

public import P.ExistsAnalyticExtension_M64527
public import P.HolomorphicBoundOfPolynomialMul_M19270

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace MonotoneTensorFunctional
variable {P : Type} (F : MonotoneTensorFunctional P)

def matrix_residue_condition (O : Option GrowthScale) (F : MonotoneTensorFunctional P) : Prop := ∀ O' ∈ O, F.dist_le_of_observable_family_close O'

private theorem matrix_residue_condition.exi_108 {Q : Type} {O : Option GrowthScale} {F : MonotoneTensorFunctional P} (hF : F.matrix_residue_condition O) (f : Q → P) :
    (F.exi_108 f).matrix_residue_condition O := fun O' h => dist_le_of_observable_family_close.exi_108 (hF O' h) f

private theorem exists_weighted_extension_1 {Z Ω : Type} [Fintype Ω] {O : Option GrowthScale} (hF : F.matrix_residue_condition O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.matrix_residue_condition O ∧ G.exi_108 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.matrix_residue_condition O ∧ G.exi_108 Sum.inl = F ∧
      ∀ x : IsCompatibleSplitIndex (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.exi_108 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.split_value_le_weighted_sum w hw hw1 σ).imp fun _ h => ⟨by simp [matrix_residue_condition], h⟩
    | some O =>
      exact (F.exists_analytic_extension_1 O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, valuation_transfer_of_weights, hle⟩ := ext
  refine ⟨G, hG, valuation_transfer_of_weights, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (is_term_eval_section (finite_product_integrality (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.pullback_distance]
  rfl

private noncomputable def mem_of_recursive_expansion (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem equivariant_prime_family_bound {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r * N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit : ∀ ω : Fin N, (if ω.val < ⌈r * N⌉₊ then a else b) =
        b + if ω.val < ⌈r * N⌉₊ then a - b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

private def exists_valuation_adapted_coordinates : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def exists_nonneg_error_bound : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem recursive_expansion_error_le (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (exists_valuation_adapted_coordinates a) (Sum.elim id (mem_of_recursive_expansion N ω) a) ≤ F.exists_nonneg_error_bound a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [exists_valuation_adapted_coordinates, exists_nonneg_error_bound, F.dist_self_1]
  · simp only [exists_valuation_adapted_coordinates, exists_nonneg_error_bound, mem_of_recursive_expansion, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.dist_self_1 p).trans_le (F.degree_nonneg_of_frame p q)]

private theorem exists_geodesic_extension {O : Option GrowthScale} (hF : F.matrix_residue_condition O) {N : ℕ} (hN : 0 < N) :
    ∃ G : MonotoneTensorFunctional (P ⊕ P × P × ℝ), G.matrix_residue_condition O ∧ G.exi_108 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.exists_nonneg_error_bound a + F.d (exists_valuation_adapted_coordinates a) (exists_valuation_adapted_coordinates b) + F.exists_nonneg_error_bound b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, valuation_transfer_of_weights, hle⟩ := F.exists_weighted_extension_1 hF (fun _ : Fin N => 1 / N) (fun _ => by positivity) hw1 (mem_of_recursive_expansion N)
  refine ⟨G, hG, valuation_transfer_of_weights, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.recursive_expansion_error_le N ω a
    have hb := F.recursive_expansion_error_le N ω b
    have t₁ := F.dist_triangle_1 (Sum.elim id (mem_of_recursive_expansion N ω) a) (exists_valuation_adapted_coordinates a) (Sum.elim id (mem_of_recursive_expansion N ω) b)
    have t₂ := F.dist_triangle_1 (exists_valuation_adapted_coordinates a) (exists_valuation_adapted_coordinates b) (Sum.elim id (mem_of_recursive_expansion N ω) b)
    rw [F.dist_comm_1] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := equivariant_prime_family_bound hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, mem_of_recursive_expansion, apply_ite (F.d p), apply_ite (F.d · q), F.dist_self_1, hs] at h₁ h₂
    have hd := F.degree_nonneg_of_frame p q
    constructor <;> nlinarith

theorem exists_metric_segment_extension (O : Option GrowthScale) (hF : F.matrix_residue_condition O) :
    ∃ G : MonotoneTensorFunctional (P ⊕ P × P × ℝ), G.matrix_residue_condition O ∧ G.exi_108 Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG valuation_transfer_of_weights noe_100 height_ratio_le using fun n : ℕ => F.exists_geodesic_extension hF n.succ_pos
  obtain ⟨H, hH, orbit_height⟩ := exists_pointwise_approximation (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => noe_100 n a b⟩
  have h_loc_19591 : H.exi_108 Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← valuation_transfer_of_weights n]
    rfl
  refine ⟨H, fun O' h => orbit_height O' (.of_forall fun n => hG n O' h), h_loc_19591, fun p q r hr => ?_⟩
  have hlo_101 : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (tendsto_distance_of_pointwise hH _ _) hlo_101 fun n => (height_ratio_le n p q r hr).1
  have h₂ := le_of_tendsto' (tendsto_distance_of_pointwise hH _ _) fun n => (height_ratio_le n p q r hr).2
  have exi_200 := H.dist_triangle_1 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.pullback_distance, h_loc_19591] at exi_200
  constructor <;> linarith

private inductive RingExpr (P : Type) : Type
  | of (p : P)
  | exists_iterate_stable_prime_subset (a b : RingExpr P) (r : ℝ)

private def RingExpr.depth : RingExpr P → ℕ
  | .of _ => 0
  | .exists_iterate_stable_prime_subset a b _ => max a.depth b.depth + 1

private def RingExpr.conjugate_projector_intertwining : RingExpr P → P
  | .of p => p
  | .exists_iterate_stable_prime_subset a _ _ => a.conjugate_projector_intertwining

private def RingExpr.modular_transition (n : ℕ) : RingExpr P → RingExpr P ⊕ RingExpr P × RingExpr P × ℝ
  | .of p => .inl (.of p)
  | .exists_iterate_stable_prime_subset a b r => if max a.depth b.depth + 1 ≤ n then .inl (.exists_iterate_stable_prime_subset a b r) else .inr (a, b, r)

private theorem RingExpr.modular_transition_of_depth_le {n : ℕ} {t : RingExpr P} (h : t.depth ≤ n) : t.modular_transition n = .inl t := by
  cases t with
  | of p => rfl
  | exists_iterate_stable_prime_subset a b r => exact ite_eq_left h

private def FiltrationPairAgreement (n : ℕ) (H K : MonotoneTensorFunctional (RingExpr P)) : Prop :=
  ∀ x : IsCompatibleSplitIndex (RingExpr P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem FiltrationPairAgreement.d_eq_local_component_add_two_mul_lift_add_sub {n : ℕ} {H K : MonotoneTensorFunctional (RingExpr P)} (h : FiltrationPairAgreement n H K) {a b : RingExpr P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (is_term_eval_section _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem exists_agreeing_functional {O : Option GrowthScale} (n : ℕ) (H : {H : MonotoneTensorFunctional (RingExpr P) // H.matrix_residue_condition O}) :
    ∃ K : {H : MonotoneTensorFunctional (RingExpr P) // H.matrix_residue_condition O}, FiltrationPairAgreement n K.1 H.1 ∧
      ∀ a b : RingExpr P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.exists_iterate_stable_prime_subset a b r) = r * H.1.d a b ∧ K.1.d (.exists_iterate_stable_prime_subset a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, valuation_transfer_of_weights, height_ratio_le⟩ := H.1.exists_metric_segment_extension O H.2
  refine ⟨⟨G.exi_108 (RingExpr.modular_transition n), hG.exi_108 _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : RingExpr.modular_transition n ∘ x.y = Sum.inl ∘ x.y := funext fun v => RingExpr.modular_transition_of_depth_le (hx v)
    rw [← valuation_transfer_of_weights]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (RingExpr.exists_iterate_stable_prime_subset a b r).modular_transition n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [pullback_distance, hnew, RingExpr.modular_transition_of_depth_le (show a.depth ≤ n by omega),
      RingExpr.modular_transition_of_depth_le (show b.depth ≤ n by omega)]
    exact height_ratio_le a b r hr

theorem exists_matrix_residue_extension (O : Option GrowthScale) (hF : F.matrix_residue_condition O) :
    ∃ (Q : Type) (G : GeodesicTensorFunctional Q) (i : P → Q), G.toMonotoneTensorFunctional.exi_108 i = F ∧ G.toMonotoneTensorFunctional.matrix_residue_condition O := by
  choose next h_loc_19329 height_ratio_le using exists_agreeing_functional (P := P) (O := O)
  let S : ℕ → {H : MonotoneTensorFunctional (RingExpr P) // H.matrix_residue_condition O} := Nat.rec ⟨F.exi_108 RingExpr.conjugate_projector_intertwining, hF.exi_108 _⟩ next
  have der_100 : ∀ n m, n ≤ m → FiltrationPairAgreement n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (h_loc_19329 m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, com_102, orbit_height⟩ := analytic_bounds_of_eventually (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (der_100 _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, FiltrationPairAgreement n G (S n).1 := fun n x hx => by
    rw [com_102]
    exact (der_100 _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨RingExpr P, ⟨G, RingExpr.exists_iterate_stable_prime_subset, fun a b r hr => ?_⟩, RingExpr.of, ?_,
    fun O' h => orbit_height O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).d_eq_local_component_add_two_mul_lift_add_sub ha hb, (hG _).d_eq_local_component_add_two_mul_lift_add_sub (b := .exists_iterate_stable_prime_subset a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).d_eq_local_component_add_two_mul_lift_add_sub (a := .exists_iterate_stable_prime_subset a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact height_ratio_le _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := RingExpr.of ∘ x.y } fun _ => le_rfl

theorem exists_bounded_galois_extension : ∃ (Q : Type) (G : GeodesicTensorFunctional Q) (i : P → Q), G.toMonotoneTensorFunctional.exi_108 i = F :=
  let ⟨Q, G, i, h, _⟩ := F.exists_matrix_residue_extension none (by simp [matrix_residue_condition]); ⟨Q, G, i, h⟩

theorem exists_analytic_matrix_extension {O : GrowthScale} (hF : F.dist_le_of_observable_family_close O) :
    ∃ (Q : Type) (G : GeodesicTensorFunctional Q) (i : P → Q), G.toMonotoneTensorFunctional.exi_108 i = F ∧ G.dist_le_of_observable_family_close O :=
  let ⟨Q, G, i, h, h'⟩ := F.exists_matrix_residue_extension (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end MonotoneTensorFunctional

end Ari_102
