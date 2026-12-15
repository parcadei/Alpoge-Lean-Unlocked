module

public import P.ExistsAnalyticExtension_M64527
public import P.HolomorphicBoundOfPolynomialMul_M19270

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace MonotoneTensorFunctional
variable {P : Type} (F : MonotoneTensorFunctional P)

def matrix_residue_condition (O : Option GrowthScale) (F : MonotoneTensorFunctional P) : Prop := ∀ O' ∈ O, F.dist_le_of_observable_family_close O'

private theorem matrix_residue_condition.exi_108 {Q : Type} {O : Option GrowthScale} {F : MonotoneTensorFunctional P} (hF : F.matrix_residue_condition O)
    (f : Q → P) : (F.exi_108 f).matrix_residue_condition O :=
  fun O' h => dist_le_of_observable_family_close.exi_108 (hF O' h) f

private theorem exists_weighted_extension_1 {Z Ω : Type} [Fintype Ω] {O : Option GrowthScale} (hF : F.matrix_residue_condition O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.matrix_residue_condition O ∧ G.exi_108 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, h_loc_23403, hle⟩ : ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.matrix_residue_condition O ∧ G.exi_108 Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.exi_108 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.split_value_le_weighted_sum w hw hw1 σ).imp fun _ h => ⟨by simp [matrix_residue_condition], h⟩
    | some O => exact (F.exists_analytic_extension_1 O (hF O rfl) w hw hw1 σ).imp fun _ h =>
        ⟨fun _ e => by cases e; exact h.1, h.2⟩
  refine ⟨G, hG, h_loc_23403, fun a b =>
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ => (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.pullback_distance _ a b))

private noncomputable def mem_of_recursive_expansion (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem equivariant_prime_family_bound {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith [hr.2])
  refine ⟨⌈r * N⌉₊ / N, ?_, ?_, fun a b => ?_⟩
  · rw [le_div_iff₀ hN']; exact Nat.le_ceil _
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (by nlinarith [hr.1])).le
  · rw [← mul_sum, sum_ite, sum_const, sum_const,
      Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin, min_eq_right hk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp

private def exists_valuation_adapted_coordinates : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def exists_nonneg_error_bound : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem recursive_expansion_error_le (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (exists_valuation_adapted_coordinates a) (Sum.elim id (mem_of_recursive_expansion N ω) a) ≤ F.exists_nonneg_error_bound a := by
  rcases a with p | z <;> simp [exists_valuation_adapted_coordinates, exists_nonneg_error_bound, mem_of_recursive_expansion, F.dist_self_1]
  split_ifs <;> simp [F.dist_self_1, F.degree_nonneg_of_frame]

private theorem exists_geodesic_extension {O : Option GrowthScale} (hF : F.matrix_residue_condition O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : MonotoneTensorFunctional (P ⊕ P × P × ℝ), G.matrix_residue_condition O ∧ G.exi_108 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.exists_nonneg_error_bound a + F.d (exists_valuation_adapted_coordinates a) (exists_valuation_adapted_coordinates b) + F.exists_nonneg_error_bound b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, h_loc_23403, h_loc_19712⟩ :=
    F.exists_weighted_extension_1 hF (fun _ : Fin N => (1 / N : ℝ)) (fun _ => by positivity) hsum (mem_of_recursive_expansion N)
  refine ⟨G, hG, h_loc_23403, fun a b => (h_loc_19712 a b).trans ?_, fun p q r hr => ?_⟩
  · refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.recursive_expansion_error_le N ω a
    rw [F.dist_comm_1] at h1
    linarith [F.recursive_expansion_error_le N ω b,
      F.dist_triangle_1 (Sum.elim id (mem_of_recursive_expansion N ω) a) (exists_valuation_adapted_coordinates a) (Sum.elim id (mem_of_recursive_expansion N ω) b),
      F.dist_triangle_1 (exists_valuation_adapted_coordinates a) (exists_valuation_adapted_coordinates b) (Sum.elim id (mem_of_recursive_expansion N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := equivariant_prime_family_bound hN hr
  have hd := F.degree_nonneg_of_frame p q
  refine ⟨(h_loc_19712 _ _).trans ?_, (h_loc_19712 _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, mem_of_recursive_expansion, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.dist_self_1, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

theorem exists_metric_segment_extension (O : Option GrowthScale) (hF : F.matrix_residue_condition O) :
    ∃ G : MonotoneTensorFunctional (P ⊕ P × P × ℝ), G.matrix_residue_condition O ∧ G.exi_108 Sum.inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG h_loc_23403 h_loc_1919 h_arg_10793 using
    fun n : ℕ => F.exists_geodesic_extension hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, h_loc_4295⟩ :=
    exists_pointwise_approximation (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => h_loc_1919 n a b⟩
  have h_le_8086 : L.exi_108 Sum.inl = F := MonotoneTensorFunctional.ext <| funext fun x =>
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n => by rw [← h_loc_23403 n]; rfl)
  refine ⟨L, fun O' h => h_loc_4295 O' (.of_forall fun n => hG n O' h), h_le_8086, fun p q r hr => ?_⟩
  have combine_arithmetic_bounds : L.d (.inl p) (.inl q) = F.d p q := by rw [← L.pullback_distance Sum.inl p q, h_le_8086]
  have t := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at t
  have h1 := le_of_tendsto_of_tendsto' (tendsto_distance_of_pointwise hL _ _) t fun n => by
    simpa using (h_arg_10793 n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (tendsto_distance_of_pointwise hL _ _) tendsto_const_nhds
    fun n => (h_arg_10793 n p q r hr).2
  have h3 := L.dist_triangle_1 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [combine_arithmetic_bounds] at h3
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

private theorem RingExpr.modular_transition_of_depth_le {n : ℕ} {t : RingExpr P} (h : t.depth ≤ n) :
    t.modular_transition n = .inl t := by
  cases t with
  | of p => rfl
  | exists_iterate_stable_prime_subset a b r => simp only [RingExpr.modular_transition]; exact if_pos h

private def FiltrationPairAgreement (n : ℕ) (H K : MonotoneTensorFunctional (RingExpr P)) : Prop :=
  ∀ x : IsCompatibleSplitIndex (RingExpr P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem FiltrationPairAgreement.d_eq_local_component_add_two_mul_lift_add_sub {n : ℕ} {H K : MonotoneTensorFunctional (RingExpr P)} (h : FiltrationPairAgreement n H K) {a b : RingExpr P}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp only [d, g]
  congr 1
  exact h _ fun v => by fin_cases v <;> simp [ha, hb]

private theorem exists_agreeing_functional {O : Option GrowthScale} (n : ℕ)
    (H : {H : MonotoneTensorFunctional (RingExpr P) // H.matrix_residue_condition O}) :
    ∃ K : {H : MonotoneTensorFunctional (RingExpr P) // H.matrix_residue_condition O}, FiltrationPairAgreement n K.1 H.1 ∧
      ∀ a b : RingExpr P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.exists_iterate_stable_prime_subset a b r) = r * H.1.d a b ∧ K.1.d (.exists_iterate_stable_prime_subset a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, height_ratio_le⟩ := H.1.exists_metric_segment_extension O H.2
  refine ⟨⟨G.exi_108 (RingExpr.modular_transition n), hG.exi_108 _⟩, fun x hx => ?_, fun a b hab r hr => ?_⟩
  · have e : RingExpr.modular_transition n ∘ x.y = Sum.inl ∘ x.y := funext fun v => RingExpr.modular_transition_of_depth_le (hx v)
    show G.val _ = _
    rw [e, ← hGH]
    rfl
  have hg : RingExpr.modular_transition n (.exists_iterate_stable_prime_subset a b r) = .inr (a, b, r) := by
    simp only [RingExpr.modular_transition]; exact if_neg (by omega)
  simp only [pullback_distance, RingExpr.modular_transition_of_depth_le (show a.depth ≤ n by omega),
    RingExpr.modular_transition_of_depth_le (show b.depth ≤ n by omega), hg]
  exact height_ratio_le a b r hr

theorem exists_matrix_residue_extension (O : Option GrowthScale) (hF : F.matrix_residue_condition O) :
    ∃ (Q : Type) (G : GeodesicTensorFunctional Q) (i : P → Q), G.toMonotoneTensorFunctional.exi_108 i = F ∧ G.toMonotoneTensorFunctional.matrix_residue_condition O := by
  choose R hRA h_loc_13445 using
    fun n (H : {H : MonotoneTensorFunctional (RingExpr P) // H.matrix_residue_condition O}) => exists_agreeing_functional n H
  let S : ℕ → {H : MonotoneTensorFunctional (RingExpr P) // H.matrix_residue_condition O} := fun n =>
    Nat.rec ⟨F.exi_108 RingExpr.conjugate_projector_intertwining, hF.exi_108 _⟩ R n
  have der_100 : ∀ n m, n ≤ m → FiltrationPairAgreement n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun x hx => (hRA m (S m) x fun v => (hx v).trans hnm).trans (ih x hx)
  have hD : ∀ (x : IsCompatibleSplitIndex (RingExpr P)) v, (x.y v).depth ≤ univ.sup fun v => (x.y v).depth :=
    fun x v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)
  have lim : ∀ x : IsCompatibleSplitIndex (RingExpr P), Tendsto (fun m => (S m).1.val x) atTop
      (𝓝 ((S (univ.sup fun v => (x.y v).depth)).1.val x)) := fun x =>
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm =>
      (der_100 _ m hm x (hD x)).symm
  obtain ⟨L, h_loc_24748, h_loc_4295⟩ := analytic_bounds_of_eventually (fun m => (S m).1) _ lim
  have agree : ∀ k, FiltrationPairAgreement k L (S k).1 := fun k x hx => by
    rw [h_loc_24748]
    exact (der_100 _ _ (le_max_left _ k) x (hD x)).symm.trans (der_100 k _ (le_max_right _ k) x hx)
  refine ⟨RingExpr P, ⟨L, RingExpr.exists_iterate_stable_prime_subset, fun p q r hr => ?_⟩, RingExpr.of, ?_,
    fun O' h => h_loc_4295 O' (.of_forall fun m => (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).d_eq_local_component_add_two_mul_lift_add_sub (h.trans (Nat.le_succ _)) (le_refl (RingExpr.exists_iterate_stable_prime_subset p q r).depth),
      (agree _).d_eq_local_component_add_two_mul_lift_add_sub (le_refl (RingExpr.exists_iterate_stable_prime_subset p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).d_eq_local_component_add_two_mul_lift_add_sub h h']
    exact h_loc_13445 _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ => le_rfl]
    rfl

theorem exists_bounded_galois_extension : ∃ (Q : Type) (G : GeodesicTensorFunctional Q) (i : P → Q), G.toMonotoneTensorFunctional.exi_108 i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.exists_matrix_residue_extension none (by simp [matrix_residue_condition])
  exact ⟨Q, G, i, h⟩

theorem exists_analytic_matrix_extension {O : GrowthScale} (hF : F.dist_le_of_observable_family_close O) :
    ∃ (Q : Type) (G : GeodesicTensorFunctional Q) (i : P → Q), G.toMonotoneTensorFunctional.exi_108 i = F ∧ G.dist_le_of_observable_family_close O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.exists_matrix_residue_extension (some O) fun _ h => by cases h; exact hF
  exact ⟨Q, G, i, h, hG O rfl⟩

end MonotoneTensorFunctional

end Ari_102
