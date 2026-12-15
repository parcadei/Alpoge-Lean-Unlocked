import P.ThetaValueTable_M75688
import P.PowMulMemOfSpanMulLe_M88735

namespace NumberFieldEmbeddings_1.polynomial_degree_condition

open ComplexArithmetic.K Matrix Eff_100 ind_102.val_166

def relation_witness_equiv_fin (g r : ℕ) : FiniteRelationWitnesses (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

def filtered_sign_index (r c i : ℕ) : ℕ := c / r ^ i % r

def lift (g r c : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => filtered_sign_index r (c / r ^ g) i, fun i => filtered_sign_index r (c % r ^ g) i)

theorem decode_fin_function {d m : ℕ} (μ : Fin d → Fin m) (j : Fin d) : filtered_sign_index m (finFunctionFinEquiv μ) j = μ j := by
  rw [filtered_sign_index, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem polarized_period_transport {g r : ℕ} (b : FiniteRelationWitnesses (Fin g) r) : AdjointGeneratingTriple.up b = lift g r (relation_witness_equiv_fin g r b) := by
  have := finProdFinEquiv.symm_apply_apply (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)
  have u : (relation_witness_equiv_fin g r b : ℕ) / r ^ g = finFunctionFinEquiv b.1 := congrArg (·.1.1) this
  have v : (relation_witness_equiv_fin g r b : ℕ) % r ^ g = finFunctionFinEquiv b.2 := congrArg (·.2.1) this
  simp only [lift, u, v, decode_fin_function, AdjointGeneratingTriple.up]

variable {ι A : Type} {t : ℕ} (e : ι ≃ Fin t)

theorem forall_equiv_range {p : ℕ → Prop} : (∀ b, p (e b)) ↔ ∀ c ∈ List.range t, p c :=
  (e.surjective.forall (p := fun c => p c)).symm.trans (by simp [Fin.forall_iff])

theorem exists_fin_iff_mem_range {p : ℕ → Prop} : (∃ b, p (e b)) ↔ ∃ c ∈ List.range t, p c :=
  (e.surjective.exists (p := fun c => p c)).symm.trans (by simp [Fin.exists_iff])

theorem get_default_map_range_1 (f : ℕ → A) (d : A) (c : Fin t) : ((List.range t).map f).getD c d = f c := by simp

theorem derivation_embedding_induction {B : Type} {l : List A} {ρ : A → B} {w : ι → B} (d : A) (h : ∀ b, ∃ a ∈ l, ρ a = w b) :
    ∃ u ∈ ind_102.FieldCoordinates.lists_of_length_1 l t, (fun b => ρ (u.getD (e b) d)) = w := by
  choose f m o using h
  exact ⟨List.ofFn fun c => f (e.symm c),
    ind_102.FieldCoordinates.mem_lists_of_length_1.2 ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => m _⟩, funext fun b => by simp [o]⟩

noncomputable def relative_differential_annulus_bound (w : List Alg_100) (b : ι) : Alg_100 := w.getD (e b) 0

theorem exists_bounded_weight_representative {v : Fin t → Alg_100} {S : Set (List Alg_100)} :
    v ∘ e ∈ Submodule.span Alg_100 (relative_differential_annulus_bound e '' S) ↔ v ∈ Submodule.span Alg_100 (smul_one_add_smul_apply t '' S) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := (LinearEquiv.funCongrLeft Alg_100 Alg_100 e).toLinearMap)
    (LinearEquiv.injective _), Set.image_image]
  rfl

theorem orthogonal_iff_mem_span [Fintype ι] {L : List (List Alg_100)} {S : Set (List Alg_100)} :
    (∀ v, (∀ r ∈ L, v ⬝ᵥ relative_differential_annulus_bound e r = 0) ↔ v ∈ Submodule.span Alg_100 (relative_differential_annulus_bound e '' S)) ↔
      ∀ v, (∀ r ∈ L, v ⬝ᵥ smul_one_add_smul_apply t r = 0) ↔ v ∈ Submodule.span Alg_100 (smul_one_add_smul_apply t '' S) :=
  (e.injective.surjective_comp_right).forall.trans (forall_congr' fun v => iff_congr
    (forall₂_congr fun r _ => Eq.congr_left (comp_equiv_dotProduct_comp_equiv v (smul_one_add_smul_apply t r) e)) (exists_bounded_weight_representative e))

variable {α : Type} [Primcodable α] {g r s x y : α → ℕ}

section
variable {β σ : Type} [Primcodable β] [Primcodable σ] {l : α → List β} {p : α × β → Prop}

theorem computable_pred_forall_mem (hp : ComputablePred p) (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, p (a, b) :=
  computable_pred_forall_mem_list (r := fun a b => p (a, b)) hp hl

theorem computable_filter_of_computable_pred [DecidablePred p] (hl : Computable l) (hp : ComputablePred p) :
    Computable fun a => (l a).filter fun b => p (a, b) := computable_filter hl (h := fun a b => decide (p (a, b))) hp.decide

theorem computable_list_map_3 {f : α × β → σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).map fun b => f (a, b) := map hl (h := fun a b => f (a, b)) hf

theorem computable_flat_map_2 {f : α × β → List σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).flatMap fun b => f (a, b) := com_100 hl (h := fun a b => f (a, b)) hf

end

@[fun_prop] theorem computable_filtered_sign_index (hr : Computable r) (hx : Computable x) (hy : Computable y) :
    Computable fun a => filtered_sign_index (r a) (x a) (y a) := is_integral_quotient_of_prime_tests (hol_100 hx (pow hr hy)) hr

theorem computable_power_square_range (hg : Computable g) (hr : Computable r) :
    Computable fun a => List.range (r a ^ g a * r a ^ g a) := exists_preimage_of_polynomial_relation (mul (pow hr hg) (pow hr hg))

variable (hg : Computable g) (hr : Computable r) (hs : Computable s) (hx : Computable x) (hy : Computable y)
include hg hr hs hx hy

theorem computable_pred_lift_congruence {c q : α → ℕ} (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • (lift (g a) (s a) (y a) + q a • t) := by
  have k {u v : α → ℕ} (hu : Computable u) (wed_100 : Computable v) := computable_pred_forall_mem_list (r := fun a i => ((c a * q a : ℕ) : ℤ) ∣
    filtered_sign_index (r a) (u a) i - c a * filtered_sign_index (s a) (v a) i) (computable_pred_dvd (by fun_prop) (by fun_prop)) (exists_preimage_of_polynomial_relation hg)
  refine (eventually_mono (k (hol_100 hx (pow hr hg)) (hol_100 hy (pow hs hg))) (k (is_integral_quotient_of_prime_tests hx (pow hr hg)) (is_integral_quotient_of_prime_tests hy (pow hs hg)))).of_eq
    fun a => ?_
  simp only [← forall_equiv_range (Equiv.refl (Fin (g a)))]
  simp [dvd_def, Classical.skolem, sub_eq_iff_eq_add', lift, Prod.ext_iff, funext_iff, mul_assoc]

theorem symplectic_pairing_lift : Computable fun a => (lift (g a) (r a) (x a)).1 ⬝ᵥ (lift (g a) (s a) (y a)).2 -
    (lift (g a) (r a) (x a)).2 ⬝ᵥ (lift (g a) (s a) (y a)).1 := by
  have k {u v : α → ℕ} (hu : Computable u) (wed_100 : Computable v) :
      Computable fun a => ∑ i : Fin (g a), (filtered_sign_index (r a) (u a) i : ℤ) * filtered_sign_index (s a) (v a) i :=
    (computable_list_sum_2 (map (exists_preimage_of_polynomial_relation hg) (h := fun a i => (filtered_sign_index (r a) (u a) i : ℤ) * filtered_sign_index (s a) (v a) i) (by fun_prop))).of_eq
      fun a => Finset.sum_range _
  exact ring_submonoid (k (hol_100 hx (pow hr hg)) (is_integral_quotient_of_prime_tests hy (pow hs hg))) (k (is_integral_quotient_of_prime_tests hx (pow hr hg)) (hol_100 hy (pow hs hg)))

end NumberFieldEmbeddings_1.polynomial_degree_condition
