import P.EquivariantCoordinateAlgebra_M95339
import P.LevelLeOfParameterSubset_M57282
import P.NormLeOneOfIntegral_M32512

namespace int_106.EffectiveFaltings_1

open Filter Int_102 Algebra.TensorProduct
open scoped TensorProduct

def padic_embedding_condition_3 (Φ : ∀ (p : ℕ) [Fact p.Prime], (Alg_100 →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (Alg_100 →+* PadicAlgCl p) → Prop}

theorem padic_embedding_condition_3.mono (h : padic_embedding_condition_3 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) : padic_embedding_condition_3 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem padic_embedding_condition_3.eve_100 (h : padic_embedding_condition_3 Φ) (k : padic_embedding_condition_3 Ψ) : padic_embedding_condition_3 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem padic_embedding_condition_3.reindex_bounded_family (k : ∀ p [Fact p.Prime] e, Ψ p e) : padic_embedding_condition_3 Ψ := .of_forall fun _ p _ _ e => k p e

theorem padic_embedding_condition_3.all {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime], (Alg_100 →+* PadicAlgCl p) → Prop}
    (h : ∀ j, padic_embedding_condition_3 (Φ j)) : padic_embedding_condition_3 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : Equ_100} [NumberField M]

theorem padic_embedding_norm_le_one (z : M) : padic_embedding_condition_3 fun _ _ e => ‖e (algebraMap M Alg_100 z)‖ ≤ 1 :=
  (mv_polynomial_differential_condition.eventually_padic_norm_le_one z).mono fun _ h p _ hp e => h p hp (e.comp (algebraMap M Alg_100))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure PadicPointProximity {p : ℕ} [Fact p.Prime] (e : Alg_100 →+* PadicAlgCl p) (r : ℝ) (w w' : R →ₐ[M] Alg_100) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : Alg_100 →+* PadicAlgCl p} {r : ℝ} {w w' w'' : R →ₐ[M] Alg_100}

omit [NumberField M] in
theorem PadicPointProximity.symm (h : PadicPointProximity x e r w w') : PadicPointProximity x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem PadicPointProximity.trans (h : PadicPointProximity x e r w w') (k : PadicPointProximity x e r w' w'') : PadicPointProximity x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using lev_100 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem PadicPointProximity.exists_root_reflection_matrix (h : PadicPointProximity x e r w w') (hr : 0 ≤ r) : PadicPointProximity x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem mul_le' {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem quadratic_estimate_of_gap {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact lev_100 (by simpa using mul_le' h1 h4) (by simpa using mul_le' h3 h2)

end

theorem exists_eval_growth_lipschitz (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) : padic_embedding_condition_3 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] Alg_100, PadicPointProximity x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .reindex_bounded_family fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (padic_embedding_norm_le_one c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.eve_100 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨lev_100 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact lev_100 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.eve_100 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using mul_le' (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      quadratic_estimate_of_gap (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem padic_product_map_estimate (hx : Algebra.adjoin M (Set.range x) = ⊤) (s : R ⊗[M] R) : padic_embedding_condition_3 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] Alg_100, PadicPointProximity x e r u u' → PadicPointProximity x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .reindex_bounded_family fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((exists_eval_growth_lipschitz x hx a).eve_100 (exists_eval_growth_lipschitz x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using mul_le' (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      quadratic_estimate_of_gap (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert mul_le' (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.eve_100 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨evr_100, blm_100, def_100⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨lev_100 a1 evr_100, ?_, ?_⟩
    · convert lev_100 a2 blm_100 using 2
      ring
    · convert lev_100 a3 def_100 using 2
      ring

end int_106.EffectiveFaltings_1
