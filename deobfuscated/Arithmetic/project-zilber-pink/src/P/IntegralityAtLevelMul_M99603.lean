import Mathlib
import P.LocalModelCompatibility_M34731
import P.ExistsResidueSpecialization_M35742

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField

section h_arg_11633
variable {R X : Type} [CommRing R] [MulAction ℂˣ X] (ev : X → R →+* ℂ)

def integrality_at_level (j : ℕ) (f : R) : Prop := ∀ (s : ℂˣ) (x : X), ev (s • x) f = s.1 ^ j * ev x f

variable {ev}
theorem integrality_at_level_zero (j : ℕ) : integrality_at_level ev j (0 : R) := fun s x => by simp
theorem integrality_at_level_add {j : ℕ} {f g : R} (hf : integrality_at_level ev j f) (hg : integrality_at_level ev j g) : integrality_at_level ev j (f + g) :=
  fun s x => by rw [map_add, map_add, hf, hg]; ring
theorem integrality_at_level_neg {j : ℕ} {f : R} (hf : integrality_at_level ev j f) : integrality_at_level ev j (-f) :=
  fun s x => by rw [map_neg, map_neg, hf]; ring
theorem integrality_at_level_mul {j k : ℕ} {f g : R} (hf : integrality_at_level ev j f) (hg : integrality_at_level ev k g) : integrality_at_level ev (j + k) (f * g) :=
  fun s x => by rw [map_mul, map_mul, hf, hg]; ring
theorem integral_one_at_zero : integrality_at_level ev 0 (1 : R) := fun s x => by simp
theorem integrality_at_level_pow {j : ℕ} {f : R} (hf : integrality_at_level ev j f) (n : ℕ) : integrality_at_level ev (j * n) (f ^ n) :=
  fun s x => by rw [map_pow, map_pow, hf, mul_pow, ← pow_mul]

theorem eq_zero_of_eval_eq_zero_on_nonzero (P : Polynomial ℂ) (h : ∀ s : ℂ, s ≠ 0 → P.eval s = 0) : P = 0 :=
  P.eq_zero_of_infinite_isRoot ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => h s hs)

variable (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0)
include hind

theorem sum_degree_slice_eq_zero {α : Type} (S : Finset α) (deg : α → ℕ) (u : α → R) (hu : ∀ t ∈ S, integrality_at_level ev (deg t) (u t))
    (h0 : ∑ t ∈ S, u t = 0) (e : ℕ) : ∑ t ∈ S, (if deg t = e then u t else 0) = 0 := by
  classical
  apply hind; intro x
  have hP := eq_zero_of_eval_eq_zero_on_nonzero (∑ t ∈ S, Polynomial.C (ev x (u t)) * Polynomial.X ^ deg t) (fun s hs => by
    have h1 := congrArg (ev (Units.mk0 s hs • x)) h0
    rw [map_sum, map_zero] at h1
    rw [← h1, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hu t ht, Units.val_mk0]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring)
  have h2 := congrArg (fun P => Polynomial.coeff P e) hP
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h2
  rw [map_sum, ← h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : deg t = e
  · simp [h]
  · rw [if_neg h, if_neg (fun h' : e = deg t => h h'.symm), map_zero]

theorem coeff_eq_zero_of_ne_level (a : ℕ →₀ R) (ha : ∀ d, integrality_at_level ev d (a d)) {j : ℕ} (hf : integrality_at_level ev j (a.sum fun _ v => v)) :
    ∀ e, e ≠ j → a e = 0 := by
  classical
  intro e he
  have h := sum_degree_slice_eq_zero hind (Finset.insertNone a.support) (fun o => o.elim j id)
    (fun o => o.elim (-(a.sum fun _ v => v)) (fun d => a d)) ?_ ?_ e
  · rw [Finset.sum_insertNone] at h
    change (if j = e then -(a.sum fun _ v => v) else 0) + ∑ d ∈ a.support, (if d = e then a d else 0) = 0 at h
    rw [if_neg (Ne.symm he), zero_add, Finset.sum_ite_eq'] at h
    split_ifs at h with h'
    · exact h
    · exact Finsupp.notMem_support_iff.1 h'
  · intro t _
    cases t with
    | none => exact integrality_at_level_neg hf
    | some d => exact ha d
  · rw [Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some, Finsupp.sum]; ring

theorem sum_eq_component_of_level (a : ℕ →₀ R) (ha : ∀ d, integrality_at_level ev d (a d)) {j : ℕ} (hf : integrality_at_level ev j (a.sum fun _ v => v)) :
    (a.sum fun _ v => v) = a j :=
  Finsupp.sum_eq_single j (fun d _ hd => coeff_eq_zero_of_ne_level hind a ha hf d hd) (fun _ => rfl)

theorem homogeneous_of_mul_homogeneous [IsDomain R] (hgr : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, integrality_at_level ev j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j)
    {r g' : R} {j' E : ℕ} (hg : integrality_at_level ev j' g') (eva_108 : g' ≠ 0) (h_loc_21209 : integrality_at_level ev (E + j') (r * g')) : integrality_at_level ev E r := by
  classical
  obtain ⟨N, h, hh, rfl⟩ := hgr r
  have hk : ∀ k ∈ Finset.range N, k ≠ E → h k = 0 := by
    intro k hk h_le_274
    have hs := sum_degree_slice_eq_zero hind (Finset.insertNone (Finset.range N)) (fun o => o.elim (E + j') (fun k => k + j'))
      (fun o => o.elim (-((∑ k ∈ Finset.range N, h k) * g')) (fun k => h k * g')) ?_ ?_ (k + j')
    · rw [Finset.sum_insertNone] at hs
      simp only [Option.elim_none, Option.elim_some, add_left_inj] at hs
      simp only [Ne.symm h_le_274, if_false, zero_add, Finset.sum_ite_eq', hk, if_true] at hs
      exact (mul_eq_zero.1 hs).resolve_right eva_108
    · intro t _
      cases t with
      | none => exact integrality_at_level_neg h_loc_21209
      | some k' => exact integrality_at_level_mul (hh k') hg
    · rw [Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some]; rw [Finset.sum_mul]; ring
  have : ∑ k ∈ Finset.range N, h k = ∑ k ∈ Finset.range N, (if k = E then h k else 0) :=
    Finset.sum_congr rfl fun k hk' => by
      split_ifs with h1
      · rfl
      · exact hk k hk' h1
  rw [this, Finset.sum_ite_eq']
  split_ifs
  · exact hh E
  · exact integrality_at_level_zero E

end h_arg_11633

theorem exists_graded_sum_of_mem_closure {R : Type} [CommRing R] (G : ℕ → AddSubgroup R)
    (hmul : ∀ d e x y, x ∈ G d → y ∈ G e → x * y ∈ G (d + e)) (h1 : (1 : R) ∈ G 0) {s : Set R}
    (hs : ∀ x ∈ s, ∃ d, x ∈ G d) {x : R} (hx : x ∈ Subring.closure s) :
    ∃ a : ℕ →₀ R, (∀ d, a d ∈ G d) ∧ (a.sum fun _ v => v) = x := by
  classical
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨d, hd⟩ := hs x hx
    refine ⟨Finsupp.single d x, fun e => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · exact h ▸ hd
    · exact zero_mem _
  | zero => exact ⟨0, fun _ => zero_mem _, Finsupp.sum_zero_index⟩
  | one =>
    refine ⟨Finsupp.single 0 1, fun e => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · exact h ▸ h1
    · exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, fun d => add_mem (ha d) (hb d), Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨-a, fun d => neg_mem (ha d), ?_⟩
    rw [Finsupp.sum_neg_index (fun _ => rfl)]; simp [Finsupp.sum]
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    refine ⟨∑ d ∈ a.support, ∑ e ∈ b.support, Finsupp.single (d + e) (a d * b e), fun n => ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]; refine sum_mem fun d _ => ?_
      rw [Finsupp.finsetSum_apply]; refine sum_mem fun e _ => ?_
      rw [Finsupp.single_apply]; split_ifs with h
      · exact h ▸ hmul d e _ _ (ha d) (hb e)
      · exact zero_mem _
    · have key : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ R), (∑ i ∈ s, g i).sum (fun _ v => v) = ∑ i ∈ s, (g i).sum (fun _ v => v) :=
        fun s g => (Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)).symm
      rw [key]
      refine (Finset.sum_congr rfl fun d _ => ?_).trans (Finset.sum_mul_sum _ _ _ _).symm
      rw [key]
      exact Finset.sum_congr rfl fun e _ => Finsupp.sum_single_index rfl

section h_arg_7937
variable {R X Ω F : Type} [CommRing R] [IsDomain R] [MulAction ℂˣ X] {ev : X → R →+* ℂ} [Field Ω] [Algebra R Ω]
  [IsFractionRing R Ω] [Field F] {Φ : F →+* Ω} {A : Subring R} {integral_matrix_candidates : Subring F} {z : R}

theorem eval_monic_add_sum {S B : Type} [CommRing S] [CommRing B] (φ : S →+* B) (n : ℕ) (c : ℕ → S) (x : B) :
    (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval₂ φ x =
      x ^ n + ∑ k ∈ Finset.range n, φ (c k) * x ^ k := by
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  rw [Fin.sum_univ_eq_sum_range (fun k => φ (c k) * x ^ k) n]

theorem monic_pow_add_lower_terms {S : Type} [CommRing S] (n : ℕ) (c : ℕ → S) :
    (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem graded_representation_of_injective_map (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0) (hΦ : Function.Injective Φ)
    (hz : algebraMap R Ω z ≠ 0)
    (h1f : ∀ a ∈ integral_matrix_candidates, ∃ j, ∃ f ∈ A, integrality_at_level ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f)
    (h_mem_1416 : ∀ f ∈ A, ∃ b : ℕ →₀ R, (∀ d, integrality_at_level ev d (b d) ∧ ∃ w ∈ integral_matrix_candidates, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω (b d)) ∧
      (b.sum fun _ v => v) = f) (a : F) :
    a ∈ integral_matrix_candidates ↔ ∃ j, ∃ f ∈ A, integrality_at_level ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f := by
  refine ⟨h1f a, fun ⟨j, f, hfA, hfd, hfe⟩ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := h_mem_1416 f hfA
  rw [sum_eq_component_of_level hind b (fun d => (hb d).1) hfd] at hfe
  obtain ⟨w, hw, hwe⟩ := (hb j).2
  have : Φ w = Φ a := mul_right_cancel₀ (pow_ne_zero j hz) (hwe.trans hfe.symm)
  exact hΦ this ▸ hw

theorem integral_descent_of_graded_decomposition [IsIntegrallyClosed R] (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0)
    (hgr : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, integrality_at_level ev j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j)
    (hz : algebraMap R Ω z ≠ 0) (h_analytic_18 : z ∈ A) (h_diff_64 : integrality_at_level ev 1 z)
    (hr : ∀ a, ∃ j f g, integrality_at_level ev j f ∧ integrality_at_level ev j g ∧ Φ a = algebraMap R Ω f / algebraMap R Ω g)
    (h1f : ∀ a ∈ integral_matrix_candidates, ∃ j, ∃ f ∈ A, integrality_at_level ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f)
    {a : F} (ha : IsIntegral integral_matrix_candidates a) :
    ∃ j f, IsIntegral A f ∧ integrality_at_level ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f := by
  classical
  obtain ⟨p, hp, hpa⟩ := ha
  set n := p.natDegree with hn
  choose e g hgA hgd has_independent_restrictions using fun k => h1f (p.coeff k).1 (p.coeff k).2
  set E := ∑ k ∈ Finset.range (n + 1), e k with h_loc_18443
  have hE : ∀ k, k < n + 1 → e k ≤ E := fun k hk =>
    Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
  set g' : ℕ → R := fun k => g k * z ^ (E * (n - k) - e k) with hg'
  have h_mem_2327 : ∀ k, g' k ∈ A := fun k => mul_mem (hgA k) (pow_mem h_analytic_18 _)
  have h_loc_13251 : ∀ k, k < n → Φ (p.coeff k).1 * algebraMap R Ω z ^ (E * (n - k)) = algebraMap R Ω (g' k) := by
    intro k hk
    have h1 : e k ≤ E * (n - k) := (hE k (by omega)).trans (Nat.le_mul_of_pos_right E (by omega))
    rw [hg', map_mul, map_pow, ← has_independent_restrictions k, mul_assoc, ← pow_add, Nat.add_sub_cancel' h1]
  have exi_115 : Φ (Polynomial.eval₂ (algebraMap integral_matrix_candidates F) a p) = 0 := by rw [hpa, map_zero]
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ, ← hn] at exi_115
  have dependent_of_height_axioms : ∀ x : integral_matrix_candidates, algebraMap integral_matrix_candidates F x = x.1 := fun _ => rfl
  simp only [dependent_of_height_axioms, map_mul, map_pow] at exi_115
  set c := Φ a * algebraMap R Ω z ^ E with hc
  have hce : c ^ n + ∑ k ∈ Finset.range n, algebraMap R Ω (g' k) * c ^ k = 0 := by
    have h2 := congrArg (· * algebraMap R Ω z ^ (E * n)) exi_115
    simp only [zero_mul, add_mul, Finset.sum_mul] at h2
    rw [← h2, add_comm (c ^ n)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [← h_loc_13251 k hk']
      have h3 : E * n = E * (n - k) + E * k := by rw [← mul_add, Nat.sub_add_cancel hk'.le]
      rw [h3, pow_add, hc, mul_pow, ← pow_mul]; ring
    · rw [hp.coeff_natDegree, hc, mul_pow, ← pow_mul, mul_comm E n]; simp
  set isa_101 : ℕ → A := fun k => ⟨g' k, h_mem_2327 k⟩ with h_loc_24499
  have hqc : (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (isa_101 k) * Polynomial.X ^ (k : ℕ)).eval₂
      ((algebraMap R Ω).comp (algebraMap A R)) c = 0 := by
    rw [eval_monic_add_sum]; exact hce
  have hcR : IsIntegral R c := ⟨_, (monic_pow_add_lower_terms n isa_101).map (algebraMap A R), by rw [Polynomial.eval₂_map]; exact hqc⟩
  obtain ⟨r, hr'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := Ω)).1 hcR
  have h_le_1793 : IsIntegral A r := ⟨_, monic_pow_add_lower_terms n isa_101, by
    apply IsFractionRing.injective R Ω
    rw [map_zero, Polynomial.hom_eval₂, hr']; exact hqc⟩
  refine ⟨E, r, h_le_1793, ?_, hr'.symm⟩
  obtain ⟨j', f', g'', hf', h_loc_24954, hfg⟩ := hr a
  by_cases h0 : g'' = 0
  · have : r = 0 := by
      apply IsFractionRing.injective R Ω; rw [hr', map_zero, hc, hfg, h0]; simp
    rw [this]; exact integrality_at_level_zero E
  · apply homogeneous_of_mul_homogeneous hind hgr h_loc_24954 h0
    have eva_108 : algebraMap R Ω g'' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Ω)).2 h0
    have : r * g'' = f' * z ^ E := IsFractionRing.injective R Ω (by
      rw [map_mul, map_mul, hr', map_pow, hc, hfg]; field_simp)
    have h_loc_8389 : integrality_at_level ev E (z ^ E) := by have := integrality_at_level_pow h_diff_64 E; rwa [one_mul] at this
    rw [this, add_comm]; exact integrality_at_level_mul hf' h_loc_8389

theorem exists_integral_candidate (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0) (hΦ : Function.Injective Φ)
    (hz : algebraMap R Ω z ≠ 0)
    (h_mem_1416 : ∀ f ∈ A, ∃ b : ℕ →₀ R, (∀ d, integrality_at_level ev d (b d) ∧ ∃ w ∈ integral_matrix_candidates, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω (b d)) ∧
      (b.sum fun _ v => v) = f)
    {a : F} {j : ℕ} {f : R} (hfA : IsIntegral A f) (hfd : integrality_at_level ev j f) (hfe : Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f) :
    IsIntegral integral_matrix_candidates a := by
  classical
  obtain ⟨p, hp, hpf⟩ := hfA
  set n := p.natDegree with hn
  choose b hb hbs using fun k => h_mem_1416 (p.coeff k).1 (p.coeff k).2
  have hsplit := sum_degree_slice_eq_zero hind ((Finset.range (n + 1)).sigma fun k => (b k).support) (fun t => t.2 + j * t.1)
    (fun t => b t.1 t.2 * f ^ t.1) (fun t _ => integrality_at_level_mul (hb t.1 t.2).1 (integrality_at_level_pow hfd t.1)) ?_ (j * n)
  · rw [Finset.sum_sigma] at hsplit
    have hH : ∑ k ∈ Finset.range (n + 1), b k (j * (n - k)) * f ^ k = 0 := by
      rw [← hsplit]; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hjn : j * n = j * (n - k) + j * k := by rw [← mul_add, Nat.sub_add_cancel hk']
      rw [Finset.sum_eq_single (j * (n - k))]
      · rw [if_pos hjn.symm]
      · intro d _ hd; rw [if_neg]; intro h; exact hd (Nat.add_right_cancel (h.trans hjn))
      · intro hnot; rw [Finsupp.notMem_support_iff.1 hnot]; simp
    have h1 : ((b n).sum fun _ v => v) = 1 := by rw [hbs n, hn, hp.coeff_natDegree]; rfl
    have hn1 : b n 0 = 1 := (sum_eq_component_of_level hind (b n) (fun d => (hb n d).1) (h1 ▸ integral_one_at_zero)).symm.trans h1
    choose w hw hwe using fun k => (hb k (j * (n - k))).2
    set nat_matrix_cast : ℕ → integral_matrix_candidates := fun k => ⟨w k, hw k⟩ with h_loc_5869
    refine ⟨_, monic_pow_add_lower_terms n nat_matrix_cast, ?_⟩
    apply hΦ
    rw [map_zero, eval_monic_add_sum]
    have hme_111 : algebraMap R Ω z ^ (j * n) ≠ 0 := pow_ne_zero _ hz
    apply mul_right_cancel₀ hme_111
    have dependent_of_height_axioms : ∀ x : integral_matrix_candidates, algebraMap integral_matrix_candidates F x = x.1 := fun _ => rfl
    simp only [zero_mul, dependent_of_height_axioms, h_loc_5869, map_add, map_sum, map_mul, map_pow]
    rw [← map_zero (algebraMap R Ω), ← hH, Finset.sum_range_succ, map_add, map_sum, Nat.sub_self, mul_zero, hn1,
      one_mul, add_mul, Finset.sum_mul, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [map_mul, map_pow, ← hwe k, ← hfe]
      have hjn : j * n = j * (n - k) + j * k := by rw [← mul_add, Nat.sub_add_cancel hk'.le]
      rw [hjn, pow_add, mul_pow, ← pow_mul]; ring
    · rw [map_pow, ← hfe, mul_pow, ← pow_mul]
  · rw [Finset.sum_sigma, Polynomial.eval₂_eq_sum_range] at *
    rw [← hpf]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [← Finset.sum_mul]; congr 1; exact hbs k


def graded_fraction_subring (ev : X → R →+* ℂ) (Φ : F →+* Ω) (A : Subring R) (z : R) (h_analytic_18 : z ∈ A) (h_diff_64 : integrality_at_level ev 1 z) : Subring F where
  carrier := {a | ∃ j, ∃ f ∈ A, integrality_at_level ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f}
  mul_mem' := by
    rintro a b ⟨j, f, hf, hd, he⟩ ⟨k, g, hg, hd', lie_bracket_eq_zero_of_ne⟩
    exact ⟨j + k, f * g, mul_mem hf hg, integrality_at_level_mul hd hd', by rw [map_mul, map_mul, pow_add, ← he, ← lie_bracket_eq_zero_of_ne]; ring⟩
  one_mem' := ⟨0, 1, one_mem _, integral_one_at_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨j, f, hf, hd, he⟩ ⟨k, g, hg, hd', lie_bracket_eq_zero_of_ne⟩
    have integral_linear_independence : integrality_at_level ev k (z ^ k) := by have := integrality_at_level_pow h_diff_64 k; rwa [one_mul] at this
    have h_loc_114 : integrality_at_level ev j (z ^ j) := by have := integrality_at_level_pow h_diff_64 j; rwa [one_mul] at this
    refine ⟨j + k, f * z ^ k + g * z ^ j, add_mem (mul_mem hf (pow_mem h_analytic_18 k)) (mul_mem hg (pow_mem h_analytic_18 j)),
      integrality_at_level_add (integrality_at_level_mul hd integral_linear_independence) ?_, ?_⟩
    · rw [add_comm j k]; exact integrality_at_level_mul hd' h_loc_114
    · rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← he, ← lie_bracket_eq_zero_of_ne, pow_add]; ring
  zero_mem' := ⟨0, 0, zero_mem _, integrality_at_level_zero 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, f, hf, hd, he⟩
    exact ⟨j, -f, neg_mem hf, integrality_at_level_neg hd, by rw [map_neg, map_neg, ← he]; ring⟩

def integral_value_subgroup (ev : X → R →+* ℂ) (Φ : F →+* Ω) (integral_matrix_candidates : Subring F) (z : R) (d : ℕ) : AddSubgroup R where
  carrier := {r | integrality_at_level ev d r ∧ ∃ w ∈ integral_matrix_candidates, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω r}
  zero_mem' := ⟨integrality_at_level_zero d, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro r r' ⟨hd, w, hw, he⟩ ⟨hd', w', hw', lie_bracket_eq_zero_of_ne⟩
    exact ⟨integrality_at_level_add hd hd', w + w', add_mem hw hw', by rw [map_add, map_add, ← he, ← lie_bracket_eq_zero_of_ne]; ring⟩
  neg_mem' := by
    rintro r ⟨hd, w, hw, he⟩
    exact ⟨integrality_at_level_neg hd, -w, neg_mem hw, by rw [map_neg, map_neg, ← he]; ring⟩

theorem mul_mem_add_level (d e : ℕ) (x y : R) (hx : x ∈ integral_value_subgroup ev Φ integral_matrix_candidates z d) (hy : y ∈ integral_value_subgroup ev Φ integral_matrix_candidates z e) :
    x * y ∈ integral_value_subgroup ev Φ integral_matrix_candidates z (d + e) := by
  obtain ⟨hd, w, hw, he⟩ := hx; obtain ⟨hd', w', hw', lie_bracket_eq_zero_of_ne⟩ := hy
  exact ⟨integrality_at_level_mul hd hd', w * w', mul_mem hw hw', by rw [map_mul, map_mul, pow_add, ← he, ← lie_bracket_eq_zero_of_ne]; ring⟩

theorem one_mem_level_zero : (1 : R) ∈ integral_value_subgroup ev Φ integral_matrix_candidates z 0 := ⟨integral_one_at_zero, 1, one_mem _, by simp⟩

end h_arg_7937

section simultaneous_projective_realization
variable {T : valuation_polynomial_data_1.CompatibleLevelOperators}

theorem integrality_at_level_iff_ideal_tuple {j : ℕ} {f : T.R} : integrality_at_level (fun x => (T.ev x).toRingHom) j f ↔ T.ideal_tuple_condition j f := Iff.rfl

theorem eq_zero_of_eval_eq_zero_3 (g : T.R) (hg : ∀ x, (T.ev x).toRingHom g = 0) : g = 0 := by
  by_contra eva_108
  have h1 : LinearIndepOn valuation_polynomial_data_1.Alg_100 id ({g} : Set T.R) := (linearIndepOn_singleton_iff valuation_polynomial_data_1.Alg_100).2 eva_108
  exact (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1) (funext fun x => hg x)

theorem exists_homogeneous_sum (f : T.R) : ∃ (N : ℕ) (g : ℕ → T.R), (∀ j, integrality_at_level (fun x => (T.ev x).toRingHom) j (g j)) ∧
    f = ∑ j ∈ Finset.range N, g j := T.transfer_invariant_valuation_predicate f

theorem constant_eval_at_zero (c : valuation_polynomial_data_1.Alg_100) : integrality_at_level (fun x => (T.ev x).toRingHom) 0 (algebraMap valuation_polynomial_data_1.Alg_100 T.R c) := fun s x => by
  show T.ev (s • x) (algebraMap _ _ c) = s.1 ^ 0 * T.ev x (algebraMap _ _ c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem mem_integral_invariants_iff (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (A : Subgroup T.G) (f : T.R) :
    f ∈ m.B V A ↔ (∀ g ∈ A, T.ρ g f = f) ∧ IsIntegral (m.A V ⊤) f := by
  constructor
  · intro hf
    let S : Subring T.R :=
      { carrier := {f | (∀ g ∈ A, T.ρ g f = f) ∧ IsIntegral (m.A V ⊤) f}
        mul_mem' := fun ha hb => ⟨fun g hg => by rw [map_mul, ha.1 g hg, hb.1 g hg], ha.2.mul hb.2⟩
        one_mem' := ⟨fun g _ => map_one _, isIntegral_one⟩
        add_mem' := fun ha hb => ⟨fun g hg => by rw [map_add, ha.1 g hg, hb.1 g hg], ha.2.add hb.2⟩
        zero_mem' := ⟨fun g _ => map_zero _, isIntegral_zero⟩
        neg_mem' := fun ha => ⟨fun g hg => by rw [map_neg, ha.1 g hg], ha.2.neg⟩ }
    exact (Subring.closure_le (t := S)).2 (fun f hf => hf) hf
  · intro hf; exact Subring.subset_closure hf

theorem extend_action_embedding (g : T.G) (f : T.R) : T.ext (T.ρ g).toRingEquiv (T.ι f) = T.ι (T.ρ g f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

end simultaneous_projective_realization

theorem polynomial_relation_8 : form_zero_locus_characterization := by
  intro D C s K T o m ε W ψ l H N core_of_structural_hypotheses V i hζ a
  classical
  set ev : T.X → T.R →+* ℂ := fun x => (T.ev x).toRingHom with exi_115
  set Φ : W.F →+* T.Ω := T.φ.comp ψ.toRingHom with h_arg_2180
  have hΦ : Function.Injective Φ := Φ.injective
  have h_analytic_2 : ∀ b, Φ b = T.φ (ψ b) := fun _ => rfl
  set z := m.z (ε.symm i) with h_arg_1171
  have theta_image_mul_scale : ∀ l', T.φ (ψ (W.ζ 1 l')) * T.ι T.ν = T.ι (m.z (ε.symm l')) := fun l' => by
    simpa using core_of_structural_hypotheses.symplectic_comparison_of_auxiliary_bounds 1 l'
  have hν : T.ι T.ν ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 T.denominator_ne_zero_and_spec.1
  have h_loc_17558 : T.φ (ψ (W.ζ 1 i)) ≠ 0 := (map_ne_zero_iff _ hΦ).2 hζ
  have hz : T.ι z ≠ 0 := by rw [h_arg_1171, ← theta_image_mul_scale i]; exact mul_ne_zero h_loc_17558 hν
  have hfi : ∀ l', T.φ (ψ (W.f i l')) * T.ι z = T.ι (m.z (ε.symm l')) := fun l' => by
    rw [h_arg_1171, ← theta_image_mul_scale i, ← theta_image_mul_scale l', LocalEvaluationField.f, map_div₀, map_div₀]; field_simp
  have hc : ∀ c : valuation_polynomial_data_1.Alg_100, T.φ (ψ (algebraMap valuation_polynomial_data_1.Alg_100 W.F c)) = T.ι (algebraMap valuation_polynomial_data_1.Alg_100 T.R c) := core_of_structural_hypotheses.cs
  have h_analytic_18 : z ∈ m.A V ⊤ := Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  have h_diff_64 : integrality_at_level ev 1 z := m.map_zeta_ratio_inv_action _
  have h_loc_24499 : ∀ c : valuation_polynomial_data_1.Alg_100, (c : ℂ) ∈ V.toSubring → algebraMap valuation_polynomial_data_1.Alg_100 T.R c ∈ m.A V ⊤ := fun c h_mem_256 =>
    Subring.subset_closure (Or.inl ⟨c, ⟨h_mem_256, by simp⟩, rfl⟩)
  have h1f : ∀ b ∈ W.Z V.toSubring i, ∃ j, ∃ f ∈ m.A V ⊤, integrality_at_level ev j f ∧ Φ b * algebraMap T.R T.Ω z ^ j =
      algebraMap T.R T.Ω f := fun b hb =>
    (generated_space_le_of_mem (S := graded_fraction_subring ev Φ (m.A V ⊤) z h_analytic_18 h_diff_64)
      (weighted_sum_bound_1 fun c h_mem_256 => ⟨0, algebraMap valuation_polynomial_data_1.Alg_100 T.R c, h_loc_24499 c h_mem_256, constant_eval_at_zero c, by rw [pow_zero, mul_one]; exact hc c⟩)
      (fun l' => ⟨1, m.z (ε.symm l'), Subring.subset_closure (Or.inr ⟨_, rfl⟩), m.map_zeta_ratio_inv_action _, by rw [pow_one]; exact hfi l'⟩)) hb
  have hgen : ∀ x ∈ (T.algebraic_relation_of_cofinite_specializations V ⊤ : Set T.R) ∪ Set.range m.z, ∃ d, x ∈ integral_value_subgroup ev Φ (W.Z V.toSubring i) z d := by
    rintro x (⟨c, h_mem_256, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨0, constant_eval_at_zero c, algebraMap valuation_polynomial_data_1.Alg_100 W.F c, le_sup_left (a := algebraic_relation_of_cofinite_specializations W.F V.toSubring) (derivation_variable_mem_supported h_mem_256.1),
        by rw [pow_zero, mul_one]; exact hc c⟩
    · refine ⟨1, m.map_zeta_ratio_inv_action k, W.f i (ε k), coordinate_mem_chart _, ?_⟩
      rw [pow_one]; have := hfi (ε k); rwa [Equiv.symm_apply_apply] at this
  have h_mem_1416 : ∀ f ∈ m.A V ⊤, ∃ b : ℕ →₀ T.R, (∀ d, integrality_at_level ev d (b d) ∧ ∃ w ∈ W.Z V.toSubring i,
      Φ w * algebraMap T.R T.Ω z ^ d = algebraMap T.R T.Ω (b d)) ∧ (b.sum fun _ v => v) = f := fun f hf => by
    obtain ⟨b, hb, hbs⟩ := exists_graded_sum_of_mem_closure (integral_value_subgroup ev Φ (W.Z V.toSubring i) z) mul_mem_add_level one_mem_level_zero hgen hf
    exact ⟨b, hb, hbs⟩
  have c1 := graded_representation_of_injective_map (A := m.A V ⊤) eq_zero_of_eval_eq_zero_3 hΦ hz h1f h_mem_1416
  have hr : ∀ b, ∃ j f g, integrality_at_level ev j f ∧ integrality_at_level ev j g ∧ Φ b = algebraMap T.R T.Ω f / algebraMap T.R T.Ω g := fun b =>
    (T.mem_range_iff_exists_quotient (T.φ (ψ b))).1 (RingHom.mem_range.2 ⟨ψ b, rfl⟩)
  have c2 : ∀ b, b ∈ W.action_mem_iff (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.ideal_tuple_condition j f ∧ T.φ (ψ b) * T.ι z ^ j = T.ι f := by
    intro b
    constructor
    · intro hb
      obtain ⟨j, f, hfi', hfd, hfe⟩ := integral_descent_of_graded_decomposition eq_zero_of_eval_eq_zero_3 exists_homogeneous_sum hz h_analytic_18 h_diff_64 hr h1f hb
      exact ⟨j, f, (mem_integral_invariants_iff m V ⊥ f).2 ⟨fun g hg => by rw [Subgroup.mem_bot.1 hg, map_one]; rfl, hfi'⟩, hfd, hfe⟩
    · rintro ⟨j, f, hfB, hfd, hfe⟩
      exact exists_integral_candidate eq_zero_of_eval_eq_zero_3 hΦ hz h_mem_1416 ((mem_integral_invariants_iff m V ⊥ f).1 hfB).2 hfd hfe
  refine ⟨c1 a, c2 a, fun M A hM hA => ?_⟩
  have h_mem_2057 : ∀ g ∈ A, T.ρ g z = z := fun g hg => by
    obtain ⟨γ, hγ, h_loc_15429⟩ := hA g |>.1 hg
    have h_loc_1107 : g ∈ m.Γ := (core_of_structural_hypotheses.is.1.norm_kronecker_eq_mul g).2 ⟨γ, generated_le_of_subset hM.2 hγ, h_loc_15429⟩
    exact (m.full z).2 (Algebra.subset_adjoin ⟨_, rfl⟩) g h_loc_1107
  rw [LocalEvaluationField.B, Subring.mem_inf, mem_arithmetic_family_iff, mem_iff_is_integral_1]
  constructor
  · rintro ⟨h_loc_24748, hIc⟩
    obtain ⟨j, f, hfB, hfd, hfe⟩ := (c2 a).1 hIc
    refine ⟨j, f, (mem_integral_invariants_iff m V A f).2 ⟨fun g hg => ?_, ((mem_integral_invariants_iff m V ⊥ f).1 hfB).2⟩, hfd, hfe⟩
    obtain ⟨γ, hγ, h_loc_15429⟩ := (hA g⁻¹).1 (inv_mem hg)
    rw [one_mul, mul_one] at h_loc_15429
    have h1 : W.π (o.mat g⁻¹) a = a := by rw [h_loc_15429]; exact h_loc_24748 γ hγ
    have h2 := core_of_structural_hypotheses.pi g⁻¹ a
    rw [h1, inv_inv] at h2
    apply IsFractionRing.injective T.R T.Ω
    calc T.ι (T.ρ g f) = T.ext (T.ρ g).toRingEquiv (T.ι f) := (extend_action_embedding g f).symm
      _ = T.ext (T.ρ g).toRingEquiv (T.φ (ψ a) * T.ι z ^ j) := by rw [hfe]
      _ = T.ext (T.ρ g).toRingEquiv (T.φ (ψ a)) * T.ι (T.ρ g z) ^ j := by rw [map_mul, map_pow, extend_action_embedding]
      _ = T.φ (ψ a) * T.ι z ^ j := by rw [← h2, h_mem_2057 g hg]
      _ = T.ι f := hfe
  · rintro ⟨j, f, hfB, hfd, hfe⟩
    obtain ⟨hfix, hfi'⟩ := (mem_integral_invariants_iff m V A f).1 hfB
    refine ⟨fun γ hγ => ?_, exists_integral_candidate eq_zero_of_eval_eq_zero_3 hΦ hz h_mem_1416 hfi' hfd hfe⟩
    obtain ⟨g, hg⟩ := (o.inj.2 (pairing_condition_of_abs_det_le γ.1)).2 ⟨1, exists_intertwining_congruence_element hγ⟩
    have hgA : g ∈ A := (hA g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩
    have h2 := core_of_structural_hypotheses.pi g a
    rw [← hg]
    apply hΦ
    rw [h_analytic_2, h_analytic_2, h2]
    apply mul_right_cancel₀ (pow_ne_zero j hz)
    calc T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a)) * T.ι z ^ j
        = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a)) * T.ι (T.ρ g⁻¹ z) ^ j := by rw [h_mem_2057 g⁻¹ (inv_mem hgA)]
      _ = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a) * T.ι z ^ j) := by rw [map_mul, map_pow, extend_action_embedding]
      _ = T.ext (T.ρ g⁻¹).toRingEquiv (T.ι f) := by rw [hfe]
      _ = T.ι (T.ρ g⁻¹ f) := extend_action_embedding _ _
      _ = T.ι f := by rw [hfix g⁻¹ (inv_mem hgA)]
      _ = T.φ (ψ a) * T.ι z ^ j := hfe.symm


end finite_scale_index.extended_lie_algebra
