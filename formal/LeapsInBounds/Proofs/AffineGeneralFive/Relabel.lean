module

public import LeapsInBounds.Proofs.AffineGeneralFive.Packets
public import LeapsInBounds.Proofs.AffineSimple.Relabel

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralFive

export AffineSimple (Rel transform)
abbrev coefficient := AffineSimple.coefficient triples

theorem recognized (u w : Word) (p : Fin 5 → Fin 5) (b : Fin 10 → Fin 10) (e : Signs)
    (hp : Function.Bijective p) (hb : Function.Bijective b) (he : ∀ i,e i≠0)
    (hc : ∀ r i,coefficient w r i = e i*coefficient u (b r) (p i)) :
    Rel {s | accepts u s} {s | accepts w s} :=
  AffineSimple.recognized triples (by decide) u w p b e hp hb he hc

end LeapsInBounds.Proofs.AffineGeneralFive
