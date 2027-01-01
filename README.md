# Short answers to questions about domination in graphs and tournaments

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.10697](https://hexagonmath.org/2612.10697).

A graph is a set of points, some of which are joined by lines. A set of points dominates the graph if every
other point is joined to a point of the set. Think of watch towers: every place has a tower or lies next to
one. In a tournament everybody plays against everybody else once, and a set of players dominates if every
other player has lost to somebody in the set.

The paper in this repository, [paper.tex](paper.tex), answers questions from five papers about such sets, and
[examples.json](examples.json) has the examples as plain lists.

| Source | Question | Answer |
| --- | --- | --- |
| Kratochvíl, Manuel, Miller, Proskurowski 1998 [1], Problem 1 | Is every unfolding graph strong unfolding? | No. The smallest connected example has 6 points. |
| Mojdeh, Samadi 2023 [2], Problem 1 | Is one of two numbers of a network with arrows always at most the other one? | No, 5 points are enough. But it is at most 4/3 of the other one, and this is best possible. |
| Klostermeyer, MacGillivray, Mohammadian Semnani, Piri 2023 [3], Questions 1.2 and 2.2 | Two questions about domination with weights | Yes, both. The first one is easy. |
| Sen, Kola 2024 [4], open problem 1 | How much can the cost of a broadcast change if one line is removed or added? | At most max(1, b - 1) for a graph with cost b if a line is removed. This is best possible for every b, and there is a similar bound for added lines. |
| Reid, McRae, S. M. and S. T. Hedetniemi 2004 [5], Problem 8 | See below | Yes, for tournaments with 14 or more players, and never for fewer. |
| The same paper, Problems 6 and 7, first half of Problem 4 | Three more questions about tournaments | Easy. The last answer, 19, is already contained in the source. |

## The question about tournaments

Two numbers of a tournament are compared.

- The longest ranking without upsets: the largest number of players that can be put in a list such that everybody
  in the list has beaten everybody below.
- The largest dominating set without superfluous players: every player who has not been chosen has lost to
  somebody in the set, and this is no longer true if any one player leaves the set.

Can the first number be smaller than the second one? Take seven players 0 to 6, where player i beats i + 1, i + 2 and
i + 4 (count on from 0 after 6). In this tournament no four players can be ranked without upsets. Now take two copies
of it, the red team and the blue team. Red player i beats blue player i and loses to all other blue players. The red
team is a dominating set, and without red player i nobody in the set beats blue player i. So the second number is at
least 7. A ranking without upsets has at most three red and three blue players, so the first number is at most 6.

These are 14 players, and the paper proves that 13 are not enough. The reason is a count of triples. Two tournaments
with the same six players are given. Then the six players can be divided into two groups such that the first group can
be ranked in the first tournament and the second group in the second one. There are 20 ways to divide six players into
a first and a second group of three. In every tournament with six players at least 12 of the 20 triples can be ranked,
and 12 + 12 is more than 20.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes less than a minute. The last line has to be
CONFIRMED. The program knows only the definitions. It tries all sets of points, all weights and all small graphs, and
it checks every example of the paper and the statements that there are no smaller ones, as far as they concern graphs
with at most 5 points.

    python3 second_check.py

This takes less than a minute, too. It shares no code with the first program and follows the proofs, also for larger
examples. They only cover small cases. That the statements hold in
general rests on the proofs, which do not use them.

[unfolding_search.c](unfolding_search.c) is a search for the question that stays open in [1], see below. It needs a
list of graphs from the program geng of [nauty](https://pallini.di.uniroma1.it/):

    cc -O2 -o unfolding_search unfolding_search.c -lm
    geng -cq 9 | ./unfolding_search

This takes about ten minutes. The last line says that 10601 of the 261080 connected graphs with 9 points pass the first
test. All of them are strong unfolding, 10287 by a theorem of [1] and the other 314 by the second test.

## What stays open

- Problem 1' of [1] is Problem 1 for graphs in which not only the whole graph but every part of it is unfolding. There
  is no counterexample with at most 9 points. The paper proves the case of two dominating sets, and that the answer is yes exactly if doubling
  a point (the copy is joined to the point and to its neighbors) never leads out of this class of graphs.
- How much can one line change the cost of a broadcast in a graph with n points?
- The second half of Problem 4 and Problem 5 of [5]. The two numbers lie between 48 and 67.

How the work was made is stated in the Acknowledgments of the paper.

## References

1. J. Kratochvíl, P. Manuel, M. Miller and A. Proskurowski, [Disjoint and unfolding domination in
   graphs](https://ajc.maths.uq.edu.au/pdf/18/ocr-ajc-v18-p277.pdf), *Australasian Journal of Combinatorics* 18
   (1998), 277-292.
2. D. A. Mojdeh and B. Samadi, [Total 2-domination number in digraphs and its dual
   parameter](https://doi.org/10.7151/dmgt.2387), *Discussiones Mathematicae Graph Theory* 43 (2023), 587-606.
3. W. F. Klostermeyer, G. MacGillivray, S. Mohammadian Semnani and F. Piri, [Efficient (j,k)-dominating
   functions](https://doi.org/10.7151/dmgt.2355), *Discussiones Mathematicae Graph Theory* 43 (2023), 115-135.
4. J. Sen and S. R. Kola, [Critical aspects in broadcast domination](https://doi.org/10.7151/dmgt.2506),
   *Discussiones Mathematicae Graph Theory* 44 (2024), 1485-1512.
5. K. B. Reid, A. A. McRae, S. M. Hedetniemi and S. T. Hedetniemi, [Domination and irredundance in
   tournaments](https://ajc.maths.uq.edu.au/pdf/29/ajc_v29_p157.pdf), *Australasian Journal of Combinatorics* 29
   (2004), 157-172.

The paper has the full list of references.

## License and citation

Programs and data: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
