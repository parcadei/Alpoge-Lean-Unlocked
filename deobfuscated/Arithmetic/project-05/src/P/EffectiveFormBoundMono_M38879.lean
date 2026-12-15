module
public import P.PoleBoundData_M68380

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {p : MvPolynomial σ ℤ} (hp : Bounded_1 g p) :
    Bounded_1 g' p := by
  exact ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, eva_108, heq⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, eva_108, heq⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

theorem height_pair_condition_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : height_pair_condition_1 g P T m k f) : height_pair_condition_1 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hsize, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => exceptional_mono_1 h (halg b), fun j => effective_form_bound_mono h (hg j)⟩,
    hsize.trans h, fun i => quot_of_size_mono h (hq i)⟩

theorem matrix_norm_convexity_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : MatrixNormConvexity g P m k f) : MatrixNormConvexity g' P m k f := by
  obtain ⟨t, ht, u, hu, hframe⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quot_of_size_mono h (hu l), hframe⟩

end w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound
