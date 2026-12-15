import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.PolynomialArithmetic
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω]

def graph_subring_condition (G : Subring (K × Ω)) : Prop := ∀ b : Ω, ((0 : K), b) ∈ G → b = 0

theorem exists_nonzero_sup_valuation (Γ : Subring (K × Ω)) (hΓ : graph_subring_condition Γ) :
    ∃ M, Γ ≤ M ∧ graph_subring_condition M ∧ ∀ G, M ≤ G → graph_subring_condition G → G = M := by
  obtain ⟨M, h_arg_2112, hM⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | graph_subring_condition G}
    (fun c hc ch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨G, hG, h⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hb
      exact hc hG b h, fun G hG => le_sSup hG⟩) Γ hΓ
  exact ⟨M, h_arg_2112, hM.prop, fun G h hG => (hM.eq_of_le hG h).symm⟩

def thi_100 (M : Subring (K × Ω)) : M →+* K := (RingHom.fst K Ω).comp M.subtype

theorem frame_precomposition_injective {M : Subring (K × Ω)} (hM : graph_subring_condition M) : Function.Injective (thi_100 M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : a.1.1 = 0 := ha
  have m : ((0 : K), a.1.2) ∈ M := by
    have := a.2
    rwa [show a.1 = (0, a.1.2) from Prod.ext h1 rfl] at this
  exact Subtype.ext (Prod.ext h1 (hM _ m))

def prime_quotient_substitution_relations (M : Subring (K × Ω)) : Subring K := (thi_100 M).range

def map_sub_sum_zsmul {M : Subring (K × Ω)} (hM : graph_subring_condition M) : M ≃+* prime_quotient_substitution_relations M :=
  RingEquiv.ofBijective (thi_100 M).rangeRestrict ⟨fun _ _ h => frame_precomposition_injective hM (congrArg Subtype.val h),
    (thi_100 M).rangeRestrict_surjective⟩

def fif_100 {M : Subring (K × Ω)} (hM : graph_subring_condition M) : prime_quotient_substitution_relations M →+* Ω :=
  ((RingHom.snd K Ω).comp M.subtype).comp (map_sub_sum_zsmul hM).symm.toRingHom

theorem period_mem_substitution_relations {M : Subring (K × Ω)} {m : K × Ω} (hm : m ∈ M) : m.1 ∈ prime_quotient_substitution_relations M := ⟨⟨m, hm⟩, rfl⟩

theorem period_map_apply_of_mem {M : Subring (K × Ω)} (hM : graph_subring_condition M) {m : K × Ω} (hm : m ∈ M) :
    fif_100 hM ⟨m.1, period_mem_substitution_relations hm⟩ = m.2 := by
  have : (⟨m.1, period_mem_substitution_relations hm⟩ : prime_quotient_substitution_relations M) = map_sub_sum_zsmul hM ⟨m, hm⟩ := rfl
  simp only [fif_100, this, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply]
  rfl

def subring_specialization_condition (B : Subring K) (g : B →+* Ω) : Prop :=
  ∀ (y : K) (ω : Ω), (∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) → y ∈ B

theorem prime_quotient_substitution_condition {M : Subring (K × Ω)} (hM : graph_subring_condition M) (hmax : ∀ G, M ≤ G → graph_subring_condition G → G = M) :
    subring_specialization_condition (prime_quotient_substitution_relations M) (fif_100 hM) := fun y ω h => by
  let Φ : (prime_quotient_substitution_relations M)[X] →+* K × Ω := RingHom.prod (eval₂RingHom (prime_quotient_substitution_relations M).subtype y) (eval₂RingHom (fif_100 hM) ω)
  have hle : M ≤ Φ.range := fun m hm => ⟨C ⟨m.1, period_mem_substitution_relations hm⟩, by
    simp only [Φ, RingHom.prod_apply, coe_eval₂RingHom, eval₂_C, period_map_apply_of_mem hM hm]; rfl⟩
  have hf : graph_subring_condition Φ.range := by
    rintro b ⟨p, hp⟩
    have h1 : eval₂ (prime_quotient_substitution_relations M).subtype y p = 0 := congrArg Prod.fst hp
    have h2 : eval₂ (fif_100 hM) ω p = b := congrArg Prod.snd hp
    rw [← h2]
    exact h p h1
  have e := hmax _ hle hf
  have hX : (y, ω) ∈ M := e ▸ ⟨X, by simp [Φ]⟩
  exact period_mem_substitution_relations hX

end w_arith.UniformTestBounds.PolynomialArithmetic
