# Dossier préparé pour Palomar

Le précontrôle mécanique complet de Palomar a réussi pour le dépôt public
`alexcour/couret-fourier-three`, au commit exact
`8f1db97e335abbfd4bb88e8441a7f564ef878917`.

Rapport de vérification : https://github.com/alexcour/couret-fourier-three/actions/runs/46245348417

Ce précontrôle est une préparation. Le dossier n'a pas encore été soumis
officiellement ni enregistré. Le dépôt doit désigner ce commit, et non la
branche qui contient ces reçus documentaires.

## Contenu sélectionné

Neuf théorèmes : 23 profils complexes normalisés, 18 sans le neutre,
couverture et fidélité de la grille gaussienne, réduction des triplets de
torsion quatre dans tout groupe abélien fini, réalisations sur les duaux
finis, transport par plongement, ordres 4/8/16 du sous-groupe des différences
et formules exactes des multiplicités de modules au carré.
Les hypothèses de torsion sont propres à chaque résultat. Les fréquences
sont divisées par l'ordre du groupe ; les valeurs complexes ne le sont pas.
Les tables selon le rang et l'originalité scientifique restent ouvertes.
Il ne s'agit pas d'une classification de graphes à isomorphisme près.

## Champs du dépôt

- Repository : `alexcour/couret-fourier-three`
- Commit : `8f1db97e335abbfd4bb88e8441a7f564ef878917`
- Comparator configuration : `comparator-fourier.json`
- Project path : vide (projet à la racine)
- Formalization metadata : `formalization.yaml` (valeur par défaut)
- Existing Palomar ID : vide (nouveau résultat)

L'auteur choisit sa relation exacte au projet et effectue l'authentification
GitHub demandée par Palomar. La revue officielle et la décision d'enregistrer
viendront ensuite. Protocole : https://submit.palomar-registry.org/llms.txt

Les 29 modules mathématiques nécessaires sont inclus ; le dépôt historique
privé n'est pas une dépendance et son historique n'a pas été transféré.
Les mentions de vérification en attente dans les métadonnées du commit
décrivent l'état au moment de sa préparation ; le présent reçu donne le
résultat du précontrôle postérieur pour ce même instantané immuable.

Pour reproduire le contrôle complet, utiliser le workflow Palomar épinglé
dans `.github/workflows/verify.yml`, en mode `full`. La syntaxe du comparateur
employée par ce pipeline est `lake comparator --config <configuration>` ;
le pipeline prépare également les noyaux indépendants et leur configuration
protégée. Une simple compilation ne remplace pas ce contrôle complet.
