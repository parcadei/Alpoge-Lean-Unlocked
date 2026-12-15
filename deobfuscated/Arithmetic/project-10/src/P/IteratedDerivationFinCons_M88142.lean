module
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain.polynomial_reduction_condition

variable {K : Type} [Field K] [CharZero K] {r : ℕ}

theorem iterated_derivation_fin_cons (v : Fin r → Derivation ℚ K K) {m : ℕ} (b : Fin r) (a : Fin m → Fin r) (y : K) :
    exists_eventual_affine_exponent (v ∘ Fin.cons b a) y = v b (exists_eventual_affine_exponent (v ∘ a) y) := by
  simp [exists_eventual_affine_exponent, List.ofFn_succ]

theorem empty_derivation_word (v : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : exists_eventual_affine_exponent (v ∘ a) y = y := by
  simp [exists_eventual_affine_exponent]

variable {τ : Type} [Fintype τ]

def iterated_derivation_coordinates (v : Fin r → Derivation ℚ K K) (x : τ → K) (p : Σ m, Fin m → Fin r) : τ → K :=
  fun l => exists_eventual_affine_exponent (v ∘ p.2) (x l)

def derivation_relation (v : Fin r → Derivation ℚ K K) (x : τ → K) (c : τ → K) : Prop :=
  ∀ (m : ℕ) (a : Fin m → Fin r), ∑ l, c l * exists_eventual_affine_exponent (v ∘ a) (x l) = 0

theorem derivation_relation_smul {v : Fin r → Derivation ℚ K K} {x c : τ → K} (hc : derivation_relation v x c) (k : K) :
    derivation_relation v x (k • c) := by
  intro m a
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc m a, mul_zero]

theorem derivation_relation_apply_derivation {v : Fin r → Derivation ℚ K K} {x c : τ → K} (hc : derivation_relation v x c)
    (b : Fin r) : derivation_relation v x fun l => v b (c l) := by
  intro m a
  have h0 := congrArg (v b) (hc m a)
  have h1 := hc (m + 1) (Fin.cons b a)
  simp only [iterated_derivation_fin_cons] at h1
  rw [map_sum, map_zero] at h0
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h0
  rw [h1, zero_add] at h0
  rw [← h0]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

open Classical in
theorem derivation_relation_eq_zero_of_support_card {v : Fin r → Derivation ℚ K K} {x : τ → K}
    (hx : derivations_and_finite_family_condition v x) :
    ∀ (n : ℕ) (c : τ → K), (Finset.univ.filter fun l => c l ≠ 0).card = n → derivation_relation v x c → c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hn hc
  by_contra eva_108
  obtain ⟨l₀, hl₀⟩ : ∃ l, c l ≠ 0 := Function.ne_iff.mp eva_108
  have hdl : ((c l₀)⁻¹ • c) l₀ = 1 := by simp [hl₀]
  have hda : derivation_relation v x ((c l₀)⁻¹ • c) := derivation_relation_smul hc _
  have hconst : ∀ l b, v b (((c l₀)⁻¹ • c) l) = 0 := by
    intro l b
    have hlt : (Finset.univ.filter fun l => v b (((c l₀)⁻¹ • c) l) ≠ 0).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨l₀, ?_, ?_⟩
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        intro h
        apply hl
        simp [h]
      · simp [hl₀]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [hdl]
        exact Derivation.map_one_eq_zero _
    exact congrFun (ih _ hlt (fun l => v b (((c l₀)⁻¹ • c) l)) rfl (derivation_relation_apply_derivation hda b)) l
  have hsum : ∑ l, ((c l₀)⁻¹ • c) l * x l = 0 := by
    simpa [empty_derivation_word] using hda 0 Fin.elim0
  have h0 := congrFun (hx _ hconst hsum) l₀
  rw [hdl] at h0
  exact one_ne_zero h0

theorem iterated_derivation_span_eq_top {v : Fin r → Derivation ℚ K K} {x : τ → K}
    (hx : derivations_and_finite_family_condition v x) : Submodule.span K (Set.range (iterated_derivation_coordinates v x)) = ⊤ := by
  classical
  by_contra eva_108
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr eva_108)
  have hfc : ∀ y : τ → K, f y = ∑ l, (f fun j => if l = j then 1 else 0) * y l := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_eq_mul, mul_comm]
  have hc : derivation_relation v x fun l => f fun j => if l = j then 1 else 0 := by
    intro m a
    have h := hle (Submodule.subset_span ⟨⟨m, a⟩, rfl⟩)
    rw [LinearMap.mem_ker, hfc] at h
    simpa [iterated_derivation_coordinates] using h
  have h0 := derivation_relation_eq_zero_of_support_card hx _ _ rfl hc
  have h_loc_23187 : ∀ l, (f fun j => if l = j then 1 else 0) = 0 := fun l => congrFun h0 l
  exact hf (LinearMap.ext fun y => by rw [hfc y]; simp [h_loc_23187])

end w_arith.V.weighted_order_bound.MatrixImplicationChain.polynomial_reduction_condition

namespace w_arith.V.weighted_order_bound.MatrixImplicationChain

open polynomial_reduction_condition in
theorem period_matrix_factor : polynomial_reduction_condition := by
  intro K _ _ r τ _ _ v x hx
  obtain ⟨s, hs, hlo_136, hli⟩ := exists_linearIndependent K (Set.range (iterated_derivation_coordinates v x))
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, hlo_136, iterated_derivation_span_eq_top hx]
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli htop)
  have hmem : ∀ b, ∃ p, iterated_derivation_coordinates v x p = (e b : τ → K) := fun b => hs (e b).2
  choose p hp using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, ?_⟩
  have hM : (Matrix.of fun b l => exists_eventual_affine_exponent (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hp b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end w_arith.V.weighted_order_bound.MatrixImplicationChain
