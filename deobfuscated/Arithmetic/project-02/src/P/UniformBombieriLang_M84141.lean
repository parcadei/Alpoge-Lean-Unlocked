module
public import P.BombieriLangOfValuationBound_M40544
public import P.BombieriLangOfDegreeHeight_M40456
public import P.LogarithmicHeightOfBombieriLang_M88319

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights

theorem uniform_bombieri_lang_1 : uniform_bombieri_lang_height_bound := fun hF G =>
  ⟨uniform_bombieri_lang_height_bound.bombieri_lang_of_valuation_bound hF G, fun _ => uniform_bombieri_lang_height_bound.bombieri_lang_of_degree_height hF G,
    uniform_bombieri_lang_height_bound.logarithmic_height_of_bombieri_lang hF G⟩

end w_arith.NumberFieldProjectiveHeights
